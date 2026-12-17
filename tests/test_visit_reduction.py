"""Compare the two endpoints using independent reachability on labelled DAGs."""

from itertools import product


def boards(graph, stock, *, ordinary=False):
    reached = {0}
    pending = [0]
    while pending:
        board = pending.pop()
        for i, inputs in enumerate(graph):
            if inputs & ~board and not (ordinary and board >> i & 1):
                continue
            target = board ^ (1 << i)
            if target.bit_count() <= stock and target not in reached:
                reached.add(target)
                pending.append(target)
    return reached


def test_three_places_separate_the_two_questions():
    line = (0, 1, 2)
    reachable = boards(line, 2)
    assert 6 in reachable and 4 not in reachable
    assert 4 in boards(line, 2, ordinary=True)


def test_every_ordered_graph_through_five_places():
    cases = 0
    for n in range(1, 6):
        root = 1 << (n-1)
        for graph in product(*(range(1 << i) for i in range(n))):
            for stock in range(2, n+1):
                pads = stock - 2
                inputs = root | (((1 << pads) - 1) << n)
                joined = graph + (0,) * pads + (inputs,)
                new = 1 << (n+pads)
                clean = root in boards(graph, stock)
                assert clean == any(x & new for x in boards(joined, stock))
                simple = boards(graph, stock, ordinary=True)
                assert (root in simple) == any(x & root for x in simple)
                cases += 1
    assert cases == 4306


def test_one_spare_and_two_price_gap():
    # Every ordered DAG, every target (including sources), all stocks.
    cases = tight = 0
    for n in range(1, 6):
        for graph in product(*(range(1 << i) for i in range(n))):
            rows = [boards(graph, stock) for stock in range(n+1)]
            for target in range(n):
                bit = 1 << target
                visit = next(s for s, row in enumerate(rows) if any(x & bit for x in row))
                clean = next(s for s, row in enumerate(rows) if bit in row)
                assert visit <= clean <= visit + 1
                for s in range(n+1):
                    if clean <= s or clean >= s + 2:
                        assert (visit <= s) == (clean <= s)
                tight += clean == visit + 1
                cases += 1
    assert cases == 1 + 4 + 24 + 256 + 5120
    assert tight > 0
