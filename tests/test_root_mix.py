"""The register game with mixtures as a Thiele machine: an independent model
of the same machine, the replay, and weakened sources that must fail."""
from collections import deque
from heapq import heappop, heappush
from itertools import product

import pytest

from research.frame import check_root_mix

SOURCE = (check_root_mix.HERE / "RootMix.v").read_text()
FIVE = (check_root_mix.HERE / "RootMixFive.v").read_text()
pytestmark = pytest.mark.per_test_timeout(3600)


def answer(k):
    return 1 << k


def upd(row, i, value):
    return row[:i] + (value,) + row[i + 1:]


def first(row, i):
    return upd(row, i, row[i] ^ answer(1))


def nxt(row, i, k):
    if k >= 2 and answer(k - 1) in row[:i] + row[i + 1:]:
        return upd(row, i, row[i] ^ answer(k))
    return row


def add(row, i, j):
    return row if i == j else upd(row, i, row[i] ^ row[j])


def erase(row, i):
    return upd(row, i, 0)


def instructions(n, top, target):
    """Every instruction with its price and kind, as a map on (row, record)."""
    for i in range(n):
        yield 0, "plain", lambda s, i=i: (first(s[0], i), s[1])
        for k in range(2, top + 1):
            yield 0, "plain", lambda s, i=i, k=k: (nxt(s[0], i, k), s[1])
        for j in range(n):
            yield 0, "add", lambda s, i=i, j=j: (add(s[0], i, j), s[1])
        yield 1, "erase", lambda s, i=i: (erase(s[0], i), s[1])
    yield 1, "keep", lambda s: (s[0], True) if answer(target) in s[0] else s


def prices(n, top, target):
    """Least total price from empty registers and open record to each state."""
    start = ((0,) * n, False)
    best, heap, tick = {start: 0}, [(0, 0, start)], 0
    table = [(price, move) for price, _, move in instructions(n, top, target)]
    while heap:
        bill, _, s = heappop(heap)
        if bill > best[s]:
            continue
        for price, move in table:
            t = move(s)
            if bill + price < best.get(t, 10 ** 9):
                best[t] = bill + price
                tick += 1
                heappush(heap, (bill + price, tick, t))
    return best


def wall(s, marks):
    return 4 * 2 ** s - 1 if marks == 0 else (marks + 5) * 2 ** s - 1


def sums(row):
    out = {0}
    for r in row:
        out |= {r ^ x for x in out}
    return out


def test_the_wall_is_the_least_total_price_with_two_registers():
    top = 7
    best = prices(2, top, top + 3)
    for marks in range(3):
        far = max(k for (row, _), bill in best.items() if bill <= marks
                  for k in range(1, top + 1) if answer(k) in sums(row))
        alone = max(k for (row, _), bill in best.items() if bill <= marks
                    for k in range(1, top + 1) if answer(k) in row)
        assert far == alone == wall(0, marks)


@pytest.mark.parametrize("target", range(1, 7))
def test_keeping_costs_the_marks_plus_one(target):
    best = prices(2, 7, target)
    least = min(bill for (_, kept), bill in best.items() if kept)
    assert least == next(m for m in range(4) if target <= wall(0, m)) + 1


def test_free_moves_undo_themselves_and_erasures_merge():
    n, top = 2, 3
    rows = list(product(range(2 ** (top + 1)), repeat=n))
    for price, kind, move in instructions(n, top, 2):
        images = [move((row, False))[0] for row in rows]
        if price == 0:
            assert len(set(images)) == len(rows)
            assert all(move((d, False))[0] == row for row, d in zip(rows, images))
        elif kind == "erase":
            assert len(set(images)) < len(rows)
            assert all(move((d, False))[0] == d for d in images)


def test_keep_sends_two_states_to_one():
    row = (answer(2), 0)
    keep = [move for _, kind, move in instructions(2, 3, 2) if kind == "keep"][0]
    assert keep((row, False)) == keep((row, True)) == (row, True)
    assert keep(((0, 0), False)) == ((0, 0), False)


def test_every_reading_that_stays_is_paid():
    n, top, target = 2, 1, 1
    states = [(row, r) for row in product((0, answer(1)), repeat=n) for r in (False, True)]
    index = {s: m for m, s in enumerate(states)}
    table = [(price, [index[move(s)] for s in states])
             for price, _, move in instructions(n, top, target)]
    kept = raised = 0
    for reading in product((0, 1), repeat=len(states)):
        if all(reading[m] <= reading[t] for _, image in table for m, t in enumerate(image)):
            kept += 1
            for price, image in table:
                for m, t in enumerate(image):
                    if reading[t] > reading[m]:
                        raised += 1
                        assert price >= 1
    assert kept > 2 and raised > 0


def test_a_free_step_that_only_sets_would_merge():
    # The reason a free step adds into its register and so undoes itself.
    setting = lambda row: upd(row, 0, row[0] | answer(1))
    assert setting((0, 0)) == setting((answer(1), 0)) != (0, 0)


def arrivals(n, top, limit):
    """First tick at which each answer stands alone, by plain free steps."""
    start = (0,) * n
    seen, queue, when = {start: 0}, deque([start]), {}
    while queue:
        row = queue.popleft()
        t = seen[row]
        for k in range(1, top + 1):
            if answer(k) in row:
                when.setdefault(k, t)
        if t == limit:
            continue
        for i in range(n):
            for k in range(1, top + 1):
                new = first(row, i) if k == 1 else nxt(row, i, k)
                key = tuple(sorted(new))
                if key not in seen:
                    seen[key] = t + 1
                    queue.append(key)
    return when


@pytest.mark.parametrize("n, times", [(2, [1, 2, 4]), (3, [1, 2, 3, 5, 7, 9, 13])])
def test_shortest_free_runs_match_the_book_table(n, times):
    when = arrivals(n, len(times) + 1, times[-1] + 2)
    assert [when[k] for k in range(1, len(times) + 1)] == times
    assert len(times) + 1 not in when


@pytest.fixture(scope="module")
def room(tmp_path_factory):
    tmp = tmp_path_factory.mktemp("mix")
    return tmp, check_root_mix.prepare(tmp)


def test_replay(room):
    tmp, coqc = room
    code, report = check_root_mix.compile_file(tmp, coqc, "RootMix.v", SOURCE)
    assert code == 0
    assert report.splitlines() == (
        ["Closed under the global context"] * len(check_root_mix.RESULTS))


MUTATIONS = {
    "free erase": ("  match x with Erase _ => 1 | Keep => 1 | _ => 0 end.",
                   "  match x with Erase _ => 0 | Keep => 1 | _ => 0 end."),
    "free keep": ("  match x with Erase _ => 1 | Keep => 1 | _ => 0 end.",
                  "  match x with Erase _ => 1 | Keep => 0 | _ => 0 end."),
    "a step that only sets": ("  | First i => upd i (fun r => N.lxor r (e 1)) R",
                              "  | First i => upd i (fun r => N.lor r (e 1)) R"),
    "a nearer wall": ("  k <= wall s (ax_total (X:=mix) tr).",
                      "  k <= wall s (ax_total (X:=mix) tr - 1)."),
    "keeping for the marks alone": (
        "target <= wall s (ax_total (X:=mix) tr - 1).",
        "target <= wall s (ax_total (X:=mix) tr - 2)."),
    "88 moves": ("Theorem the_89_move_run : exists tr R, length tr = 89 /\\ Forall plain tr /\\",
                 "Theorem the_89_move_run : exists tr R, length tr = 88 /\\ Forall plain tr /\\"),
    "a higher price on every rise": (
        "  forall R r x, ax_exits (X:=mix_reread) (R, r) x -> mix_cost x >= 1.",
        "  forall R r x, ax_exits (X:=mix_reread) (R, r) x -> mix_cost x >= 2."),
    "sums in the timed game": (
        "  match x with First _ | Next _ _ => True | _ => False end.",
        "  match x with First _ | Next _ _ | Add _ _ => True | _ => False end."),
}


@pytest.mark.parametrize("name", sorted(MUTATIONS))
def test_weakened_source_fails(room, name):
    tmp, coqc = room
    old, new = MUTATIONS[name]
    assert SOURCE.count(old) == 1
    code, report = check_root_mix.compile_file(tmp, coqc, "Mutant.v", SOURCE.replace(old, new))
    assert code != 0 and "Error" in report


def test_sources_declare_nothing():
    for name, source in (("RootMix.v", SOURCE), ("RootMixFive.v", FIVE)):
        for word in ("Axiom", "Admitted", "Parameter", "Hypothesis", "admit"):
            assert word not in source
        assert check_root_mix.asked(source) == check_root_mix.FILES[name]
