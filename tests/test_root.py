"""The root theorems: replay, an independent count over small machines, and
mutated statements that must not compile."""
from itertools import product
from pathlib import Path

import pytest

from research.frame import check_root

SOURCE = (check_root.HERE / "Root.v").read_text()
pytestmark = pytest.mark.per_test_timeout(600)


def machines(n, k):
    """Every machine on n states with k instructions and a reading in 0..n-1."""
    for table in product(range(n), repeat=n * k):
        step = [table[s * k:(s + 1) * k] for s in range(n)]
        for reading in product(range(n), repeat=n):
            yield step, reading


def grows(step, reading):
    return all(reading[s] <= reading[t] for s, row in enumerate(step) for t in row)


def rooms(step, n, k):
    for mask in range(1, 2 ** n):
        room = [s for s in range(n) if mask >> s & 1]
        if all(step[s][i] in room for s in room for i in range(k)):
            yield room


def apart(step, room, i):
    return len({step[s][i] for s in room}) == len(room)


def reach(step, s, k):
    seen, todo = {s}, [s]
    while todo:
        x = todo.pop()
        for i in range(k):
            if step[x][i] not in seen:
                seen.add(step[x][i])
                todo.append(step[x][i])
    return seen


@pytest.mark.parametrize("n,k", [(1, 1), (2, 1), (2, 2), (3, 1), (3, 2)])
def test_small_machines_obey_the_root(n, k):
    members = raising = 0
    for step, reading in machines(n, k):
        if not grows(step, reading):
            continue
        for room in rooms(step, n, k):
            for s in room:
                for i in range(k):
                    if reading[step[s][i]] > reading[s]:
                        raising += 1
                        assert not apart(step, room, i)
        for x in range(n):
            for y in reach(step, x, k):
                if reading[y] > reading[x]:
                    assert x not in reach(step, y, k)
        rise = any(reading[y] > reading[0] for y in reach(step, 0, k))
        if rise:
            members += 1
            assert not all(apart(step, list(range(n)), i) for i in range(k))
            for room in rooms(step, n, k):
                if 0 in room:
                    assert any(reading[step[s][i]] > reading[s] and not apart(step, room, i)
                               for s in room for i in range(k))
    if n == 1:
        assert members == 0 == raising
    else:
        assert members > 0 and raising > 0


def test_rises_are_counted():
    n, k = 3, 2
    for step, reading in machines(n, k):
        if not grows(step, reading):
            continue
        for word in product(range(k), repeat=4):
            for s in range(n):
                x, count = s, 0
                for i in word:
                    count += reading[step[x][i]] > reading[x]
                    x = step[x][i]
                assert count + reading[s] <= reading[x]
                assert count <= n - 1 - reading[s]


def test_each_premise_is_needed():
    # Without growth a move can raise the reading and merge nothing.
    toggle = ([(1,), (0,)], (0, 1))
    assert not grows(*toggle) and apart(toggle[0], [0, 1], 0)
    assert toggle[1][toggle[0][0][0]] > toggle[1][0]
    # A room the instruction leaves holds no merge: the latch seen from one state.
    latch = ([(1,), (1,)], (0, 1))
    assert grows(*latch) and apart(latch[0], [0], 0)
    assert not apart(latch[0], [0, 1], 0)
    # In the unbounded room of the whole numbers the successor raises and merges nothing.
    assert len({s + 1 for s in range(1000)}) == 1000


@pytest.fixture(scope="module")
def room(tmp_path_factory):
    tmp = tmp_path_factory.mktemp("root")
    return tmp, check_root.prepare(tmp)


def test_replay(room):
    tmp, coqc = room
    code, report = check_root.compile_root(tmp, coqc, SOURCE)
    assert code == 0
    assert report.splitlines() == ["Closed under the global context"] * len(check_root.RESULTS)


MUTATIONS = {
    "growth": ("  ax_grows (X:=X) -> NoDup row -> closed_under row i -> In s row ->\n"
               "  ax_exits (X:=X) s i -> ~ keeps_apart row i.\nProof.\n"
               "  intros grows nd cl hs ex apart.",
               "  NoDup row -> closed_under row i -> In s row ->\n"
               "  ax_exits (X:=X) s i -> ~ keeps_apart row i.\nProof.\n"
               "  intros nd cl hs ex apart."),
    "closure": ("  ax_grows (X:=X) -> NoDup row -> closed_under row i -> In s row ->",
                "  ax_grows (X:=X) -> NoDup row -> True -> In s row ->"),
    "no merges": ("Theorem room_for_turns :\n  (forall i, ax_step_injective X i) ->",
                  "Theorem room_for_turns :\n  True ->"),
    "starts in the room": ("  NoDup row -> closed row -> (forall x, starts x -> In x row) ->\n"
                           "  exists s i, In s row /\\ ax_exits (X:=X) s i /\\\n"
                           "    ax_cost A P X i >= 1 /\\ ~ keeps_apart row i.",
                           "  NoDup row -> closed row -> True ->\n"
                           "  exists s i, In s row /\\ ax_exits (X:=X) s i /\\\n"
                           "    ax_cost A P X i >= 1 /\\ ~ keeps_apart row i."),
    "the rise": ("  ax_grows (X:=X) ->\n"
                 "  ~ bp_le P (read (ax_run (X:=X) w x)) (read x) ->\n"
                 "  ax_run (X:=X) u (ax_run (X:=X) w x) <> x.",
                 "  ax_grows (X:=X) ->\n  True ->\n"
                 "  ax_run (X:=X) u (ax_run (X:=X) w x) <> x."),
    "no fall": ("  ax_grows (X:=X) ->\n"
                "  ~ bp_le P (read (ax_run (X:=X) w x)) (read x) ->\n"
                "  ax_run (X:=X) u (ax_run (X:=X) w x) <> x.",
                "  True ->\n"
                "  ~ bp_le P (read (ax_run (X:=X) w x)) (read x) ->\n"
                "  ax_run (X:=X) u (ax_run (X:=X) w x) <> x."),
}


@pytest.mark.parametrize("name", sorted(MUTATIONS))
def test_weakened_statement_fails(room, name):
    tmp, coqc = room
    old, new = MUTATIONS[name]
    assert SOURCE.count(old) == 1
    code, report = check_root.compile_root(tmp, coqc, SOURCE.replace(old, new))
    assert code != 0 and "Error" in report


def test_source_declares_nothing():
    for word in ("Axiom", "Admitted", "Parameter", "Hypothesis", "admit"):
        assert word not in SOURCE
    asked = [line.split()[2].rstrip(".") for line in SOURCE.splitlines()
             if line.startswith("Print Assumptions ")]
    assert tuple(asked) == check_root.RESULTS
    assert Path(check_root.HERE / "ButtonLaw.v").exists()
