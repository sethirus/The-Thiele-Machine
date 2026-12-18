"""The penny game on a dependency graph as a Thiele machine: an independent
model of the same machine, the replay, and weakened sources that must fail."""
from heapq import heappop, heappush
from itertools import combinations, product
import random

import pytest

from research.frame import check_root_graph

GRAPH = (check_root_graph.HERE / "RootGraph.v").read_text()
TREE = (check_root_graph.HERE / "RootTree.v").read_text()
ALL = (check_root_graph.HERE / "RootTreeAll.v").read_text()
pytestmark = pytest.mark.per_test_timeout(3600)


def tree_preds(h):
    def preds(v):
        if v == 0 or v >= 2 ** (h + 1):
            return ()
        return (2 * v, 2 * v + 1) if v < 2 ** h else (0,)
    return preds


def chain_preds(v):
    return () if v == 0 else (v - 1,)


def ready(preds, c, v):
    return all(not preds(u) or u in c for u in preds(v))


def flip(preds, sp, v, c):
    if preds(v) and v not in c and ready(preds, c, v) and len(c) < sp:
        return c | {v}
    if v in c and ready(preds, c, v):
        return c - {v}
    return c


def wipe(preds, v, c):
    return c - {v} if v in c and not ready(preds, c, v) else c


def moves(preds, sp, target, nodes):
    """Every instruction with its price, as a map on (board, record)."""
    for v in nodes:
        yield 0, lambda s, v=v: (flip(preds, sp, v, s[0]), s[1])
        yield 1, lambda s, v=v: (wipe(preds, v, s[0]), s[1])
    yield 1, lambda s: (s[0], True) if target in s[0] else s


def prices(preds, sp, target, nodes):
    """Least total price from the empty board and open record to each state."""
    start = (frozenset(), False)
    best, heap, tick = {start: 0}, [(0, 0, start)], 0
    table = list(moves(preds, sp, target, nodes))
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


def cover(best, node):
    return min((bill for (c, _), bill in best.items() if node in c), default=None)


def settle(best):
    return min((bill for (_, kept), bill in best.items() if kept), default=None)


@pytest.mark.parametrize("sp", [2, 3])
def test_the_chain_is_the_strip(sp):
    # On the chain the general machine has the strip's reach wall.
    last = 2 ** sp - 1 + 3 * 2 ** (sp - 2) + 1
    best = prices(chain_preds, sp, last + 5, range(last + 1))
    for marks in range(3):
        far = max(max(c, default=0) for (c, _), bill in best.items() if bill <= marks)
        assert far == 2 ** sp - 1 + marks * 2 ** (sp - 2)


@pytest.mark.parametrize("h", [1, 2, 3])
def test_small_trees(h):
    nodes = range(2 ** (h + 1))
    best = prices(tree_preds(h), h + 2, 1, nodes)
    assert cover(best, 1) == 0 and settle(best) == 1
    tight = prices(tree_preds(h), h + 1, 1, nodes)
    assert cover(tight, 1) is None and settle(tight) is None


def random_graph(rng, size):
    """A loop-free graph on 1..size whose predecessors have larger numbers."""
    table = {0: ()}
    for v in range(1, size + 1):
        later = [u for u in range(v + 1, size + 1) if rng.random() < 0.5]
        table[v] = tuple(later) or (0,)
    return lambda v: table.get(v, ())


def test_keeping_costs_the_cover_price_plus_one():
    rng = random.Random(22)
    seen = set()
    for _ in range(40):
        size, sp = rng.randint(3, 5), rng.randint(2, 4)
        preds = random_graph(rng, size)
        for target in range(1, size + 1):
            best = prices(preds, sp, target, range(size + 2))
            least = cover(best, target)
            assert settle(best) == (None if least is None else least + 1)
            seen.add(least)
    assert {None, 0, 1} <= seen


def boards(sp, nodes):
    for size in range(sp + 1):
        for c in combinations(nodes, size):
            yield frozenset(c)


def test_flips_undo_themselves_and_wipes_merge():
    rng = random.Random(7)
    for _ in range(20):
        size, sp = 5, rng.randint(2, 4)
        preds = random_graph(rng, size)
        good = list(boards(sp, range(1, size + 1)))
        for v in range(size + 2):
            images = [flip(preds, sp, v, c) for c in good]
            assert len(set(images)) == len(good)
            assert all(flip(preds, sp, v, d) == c for c, d in zip(good, images))
            for c in good:
                if wipe(preds, v, c) != c:
                    assert wipe(preds, v, wipe(preds, v, c)) == wipe(preds, v, c)


def test_a_node_that_needs_itself_makes_a_free_move_merge():
    # The reason the statements about free moves ask for a loop-free graph.
    preds = lambda v: (v,) if v == 1 else ()
    held, empty = frozenset({1}), frozenset()
    assert flip(preds, 2, 1, held) == flip(preds, 2, 1, empty) == empty


def test_every_reading_that_stays_is_paid():
    preds, sp, target, nodes = tree_preds(1), 2, 1, (1, 2, 3)
    states = [(c, r) for c in boards(sp, nodes) for r in (False, True)]
    index = {s: n for n, s in enumerate(states)}
    table = [(price, [index[move(s)] for s in states])
             for price, move in moves(preds, sp, target, nodes)]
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
    preds, sp, v, c = tree_preds(1), 3, 2, frozenset()
    place = lambda b: b | {v} if v not in b and ready(preds, b, v) and len(b) < sp else b
    assert place(c) == place(place(c)) and place(c) != c


@pytest.fixture(scope="module")
def room(tmp_path_factory):
    tmp = tmp_path_factory.mktemp("graph")
    return tmp, check_root_graph.prepare(tmp)


def closed(name):
    return ["Closed under the global context"] * len(check_root_graph.FILES[name])


def test_replay(room):
    tmp, coqc = room
    for name, source in (("RootGraph.v", GRAPH), ("RootTree.v", TREE)):
        code, report = check_root_graph.compile_file(tmp, coqc, name, source)
        assert code == 0 and report.splitlines() == closed(name)


GRAPH_MUTATIONS = {
    "free commit": ("  | Pebble _ => 0\n  | Commit => 1\n", "  | Pebble _ => 0\n  | Commit => 0\n"),
    "free wipe": ("  | Pebble (Merge _) => 1\n", "  | Pebble (Merge _) => 0\n"),
    "placing that stays put": (
        "  if g_place v C then ins v C else if g_lift v C then del v C else C.",
        "  if g_place v C then ins v C else C."),
    "a higher settle floor": ("    b + 1 <= ax_total (X:=graph) tr.",
                              "    b + 2 <= ax_total (X:=graph) tr."),
    "a cheaper settle run": ("ax_total (X:=graph) (map Pebble ms ++ [Commit]) = w + 1.",
                             "ax_total (X:=graph) (map Pebble ms ++ [Commit]) = w."),
    "loops allowed": ("Theorem gfree_keeps_apart D D' m : loop_free -> ggood D",
                      "Theorem gfree_keeps_apart D D' m : True -> ggood D"),
    "bad boards": ("  forall D r x, ggood D -> ax_exits (X:=greread) (D, r) x -> graph_cost x >= 1.",
                   "  forall D r x, True -> ax_exits (X:=greread) (D, r) x -> graph_cost x >= 1."),
}
TREE_MUTATIONS = {
    "a higher reach floor": (
        "In 1 D ->\n  1 + (h - 6) <= ax_total (X:=tree h) tr.",
        "In 1 D ->\n  2 + (h - 6) <= ax_total (X:=tree h) tr."),
    "a higher settle floor": ("  2 + (h - 6) <= ax_total (X:=tree h) tr.",
                              "  3 + (h - 6) <= ax_total (X:=tree h) tr."),
    "one more height": ("Theorem tree_member h : 1 <= h <= 133 ->",
                        "Theorem tree_member h : 1 <= h <= 134 ->"),
    "keeping for the game's price": ("  ax_total (X:=tree h) tr <= price h + 1.",
                                     "  ax_total (X:=tree h) tr <= price h."),
    "short trees in the floor": ("Theorem tree_reach_floor h : 5 <= h ->",
                                 "Theorem tree_reach_floor h : 4 <= h ->"),
    "keeping at the cover price": ("     price h + 1 <= ax_total (X:=tree h) tr).\nProof.\n  intros [(ms",
                                   "     price h + 2 <= ax_total (X:=tree h) tr).\nProof.\n  intros [(ms"),
}


@pytest.mark.parametrize("name", sorted(GRAPH_MUTATIONS))
def test_weakened_graph_source_fails(room, name):
    tmp, coqc = room
    old, new = GRAPH_MUTATIONS[name]
    assert GRAPH.count(old) == 1
    code, report = check_root_graph.compile_file(tmp, coqc, "Mutant.v", GRAPH.replace(old, new))
    assert code != 0 and "Error" in report


@pytest.mark.parametrize("name", sorted(TREE_MUTATIONS))
def test_weakened_tree_source_fails(room, name):
    tmp, coqc = room
    check_root_graph.compile_file(tmp, coqc, "RootGraph.v", GRAPH)
    old, new = TREE_MUTATIONS[name]
    assert TREE.count(old) == 1
    code, report = check_root_graph.compile_file(tmp, coqc, "TreeMutant.v", TREE.replace(old, new))
    assert code != 0 and "Error" in report


def test_sources_declare_nothing():
    for name, source in (("RootGraph.v", GRAPH), ("RootTree.v", TREE), ("RootTreeAll.v", ALL)):
        for word in ("Axiom", "Admitted", "Parameter", "Hypothesis", "admit"):
            assert word not in source
        assert check_root_graph.asked(source) == check_root_graph.FILES[name]
