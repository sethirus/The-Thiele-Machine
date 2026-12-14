"""Independent finite checks of the two-list theorem. The general proof is in Coq."""
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path

from research.uncomputation.tree_clock_tools.liu import canon, liu_merge

ROOT = Path(__file__).resolve().parents[1]


def schedules(x, y):
    steps = len(x) + len(y) - 2
    for left in combinations(range(steps), len(x)-1):
        i = j = 0
        z = [x[i] + y[j]]
        for t in range(steps):
            if t in left:
                i += 1
            else:
                j += 1
            z.append(x[i] + y[j])
        yield tuple(z)


@lru_cache(maxsize=2048)
def reports(x):
    return frozenset((k, t) for i, u in enumerate(x)
                     for k in range(min(x[i:])+1) for t in range(u+1))


def rule(x, y):
    a, b = reports(x), reports(y)
    return a | b | {(k, t) for i, u in a for j, v in b
                    for k in range(i+j+1) for t in range(min(u+j, i+v)+1)}


def matched(x, y):
    # Dynamic program on the two fingers, including both endpoints.
    visited = {(0, 0)}
    for i, u in enumerate(x):
        for j, v in enumerate(y):
            if u <= v and ((i-1, j) in visited or (i, j-1) in visited):
                visited.add((i, j))
    return (len(x)-1, len(y)-1) in visited


def test_exact_reports_and_one_witness():
    lists = [(0, *xs) for n in range(4) for xs in product(range(3), repeat=n)]
    for x, y in product(lists, repeat=2):
        assert matched(x, y) == (reports(x) <= reports(y))
        bills = rule(x, y)
        seen = set()
        for z in schedules(x, y):
            assert bills <= reports(z)
            seen.add(reports(z))
        assert bills in seen
        # liu_merge emits only turning points. The actual moves are above.
        assert reports(tuple(liu_merge(canon(x), canon(y)))) == bills


def test_drawer_and_its_reverse_order():
    x = (0, 1, 2, 3, 4, 3, 2, 1, 2)
    y = (0, 1, 2, 3, 4, 5, 4, 3)
    assert max(y + tuple(y[-1]+u for u in x[1:])) == 7
    assert (4, 6) in rule(x, y)
    assert min(map(max, schedules(x, y))) == 6
    assert tuple(liu_merge(canon(x), canon(y))) == (0, 4, 1, 6, 4, 5, 5)
    source = (ROOT / "monograph/tree_hills.tex").read_text()
    for row in (x, y):
        assert "&".join(map(str, row)) in source
    for name in ("monograph", "thiele_machine_math_spec"):
        text = (ROOT / f"monograph/{name}.tex").read_text()
        assert text.count(r"\input{tree_hills.tex}") == 1
        assert text.index("sharing.tex") < text.index("tree_hills.tex") < text.index("tree_join.tex")


def test_equal_peak_and_finish_can_require_different_space_later():
    # Both reach 3 and end at 2. The first can still drop to zero.
    x, y = (0, 3, 0, 2), (0, 3, 2)
    assert max(x) == max(y) and x[-1] == y[-1]
    assert reports(x) < reports(y)
    friend = (0, 3, 1)
    assert min(map(max, schedules(x, friend))) == 3
    assert min(map(max, schedules(y, friend))) == 4


def test_pause_for_a_third_list():
    x, y = (0, 4, 1, 2), (0, 5, 3)
    best = tuple(liu_merge(canon(x), canon(y)))
    # Pausing the joint schedule is equivalent to pausing the two arms
    # together. Compare against every order of the original three lists.
    for third in ((0,), (0, 3, 0, 1), (0, 5, 2), (0, 0, 7, 1)):
        need = min(max(z) for xy in schedules(x, y) for z in schedules(xy, third))
        assert min(map(max, schedules(best, third))) == need
