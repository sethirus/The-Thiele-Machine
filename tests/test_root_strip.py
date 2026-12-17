"""The strip game as a Thiele machine: an independent model of the same
machine, the replay, and weakened definitions that must not compile."""
from heapq import heappop, heappush
from itertools import combinations, product

import pytest

from research.frame import check_root_strip

SOURCE = (check_root_strip.HERE / "RootStrip.v").read_text()
pytestmark = pytest.mark.per_test_timeout(3600)


def held(k, c):
    return k == 1 or k - 1 in c


def flip(sp, k, c):
    if k >= 1 and k not in c and held(k, c) and len(c) < sp:
        return c | {k}
    if k in c and held(k, c):
        return c - {k}
    return c


def wipe(k, c):
    return c - {k} if k in c and k >= 2 and k - 1 not in c else c


def moves(sp, target, last):
    """Every instruction with its price, as a map on (board, record)."""
    for k in range(1, last + 1):
        yield 0, lambda s, k=k: (flip(sp, k, s[0]), s[1])
        yield 1, lambda s, k=k: (wipe(k, s[0]), s[1])
    yield 1, lambda s: (s[0], True) if target in s[0] else s


def prices(sp, target, last):
    """Least total price from the empty board and open record to each state."""
    start = (frozenset(), False)
    best, heap, tick = {start: 0}, [(0, 0, start)], 0
    table = list(moves(sp, target, last))
    while heap:
        bill, _, s = heappop(heap)
        if bill > best[s]:
            continue
        for price, move in table:
            t = move(s)
            if bill + price < best.get(t, 99):
                best[t] = bill + price
                tick += 1
                heappush(heap, (bill + price, tick, t))
    return best


def settle_wall(sp, bill):
    return 2 ** sp - 1 if bill <= 2 else 2 ** sp - 1 + (bill - 2) * 2 ** (sp - 2)


@pytest.mark.parametrize("sp", [2, 3])
def test_settle_wall_is_the_least_total_price(sp):
    for target in range(1, settle_wall(sp, 4) + 2):
        best = prices(sp, target, target)
        least = best.get((frozenset(), True))
        expected = next((b for b in range(1, 6) if target <= settle_wall(sp, b)), None)
        assert least == expected


@pytest.mark.parametrize("sp", [2, 3])
def test_reach_wall_bounds_every_run(sp):
    last = 2 ** sp - 1 + 3 * 2 ** (sp - 2) + 1
    best = prices(sp, last + 5, last)
    for marks in range(3):
        far = max(max(c, default=0) for (c, _), bill in best.items() if bill <= marks)
        assert far == 2 ** sp - 1 + marks * 2 ** (sp - 2)


def boards(sp, last):
    for size in range(sp + 1):
        for c in combinations(range(1, last + 1), size):
            yield frozenset(c)


def test_flips_undo_themselves_and_wipes_merge():
    sp, last = 3, 6
    good = list(boards(sp, last))
    for k in range(0, last + 2):
        images = [flip(sp, k, c) for c in good]
        assert len(set(images)) == len(good)
        assert all(flip(sp, k, d) == c for c, d in zip(good, images))
        for c in good:
            if wipe(k, c) != c:
                assert wipe(k, wipe(k, c)) == wipe(k, c)


def test_every_reading_that_stays_is_paid():
    sp, last, target = 2, 3, 2
    states = [(c, r) for c in boards(sp, last) for r in (False, True)]
    index = {s: n for n, s in enumerate(states)}
    table = [(price, [index[move(s)] for s in states]) for price, move in moves(sp, target, last)]
    kept = raised = 0
    for reading in product((0, 1), repeat=len(states)):
        if all(reading[n] <= reading[t] for _, image in table for n, t in enumerate(image)):
            kept += 1
            for price, image in table:
                for n, t in enumerate(image):
                    if reading[t] > reading[n]:
                        raised += 1
                        assert price >= 1
    assert kept > 2 and raised > 0


def test_a_free_stay_put_placing_would_merge():
    # The reason a placing and its lifting are one instruction.
    sp, k, c = 2, 1, frozenset()
    place = lambda b: b | {k} if k not in b and held(k, b) and len(b) < sp else b
    assert place(c) == place(place(c)) and place(c) != c


@pytest.fixture(scope="module")
def room(tmp_path_factory):
    tmp = tmp_path_factory.mktemp("strip")
    return tmp, check_root_strip.prepare(tmp)


def test_replay(room):
    tmp, coqc = room
    code, report = check_root_strip.compile_strip(tmp, coqc, SOURCE)
    assert code == 0
    assert report.splitlines() == (
        ["Closed under the global context"] * len(check_root_strip.RESULTS))


MUTATIONS = {
    "free commit": ("  | Pebble _ => 0\n  | Commit => 1\n", "  | Pebble _ => 0\n  | Commit => 0\n"),
    "free wipe": ("  | Pebble (Merge _) => 1\n", "  | Pebble (Merge _) => 0\n"),
    "placing that stays put": (
        "  if can_place k c then ins k c else if can_lift k c then del k c else c.",
        "  if can_place k c then ins k c else c."),
    "a lower wall": ("  N <= settle_wall sp (ax_total (X:=strip) tr).",
                     "  N <= settle_wall sp (ax_total (X:=strip) tr - 1)."),
    "a nearer reach": ("  k <= 2 ^ sp - 1 + ax_total (X:=strip) tr * 2 ^ (sp - 2).",
                       "  k <= 2 ^ sp - 2 + ax_total (X:=strip) tr * 2 ^ (sp - 2)."),
    "bad boards": ("  forall c r x, good sp c -> ax_exits (X:=reread) (c, r) x -> strip_cost x >= 1.",
                   "  forall c r x, True -> ax_exits (X:=reread) (c, r) x -> strip_cost x >= 1."),
}


@pytest.mark.parametrize("name", sorted(MUTATIONS))
def test_weakened_source_fails(room, name):
    tmp, coqc = room
    old, new = MUTATIONS[name]
    assert SOURCE.count(old) == 1
    code, report = check_root_strip.compile_strip(tmp, coqc, SOURCE.replace(old, new))
    assert code != 0 and "Error" in report


def test_source_declares_nothing():
    for word in ("Axiom", "Admitted", "Parameter", "Hypothesis", "admit"):
        assert word not in SOURCE
    asked = [line.split()[2].rstrip(".") for line in SOURCE.splitlines()
             if line.startswith("Print Assumptions ")]
    assert tuple(asked) == check_root_strip.RESULTS
