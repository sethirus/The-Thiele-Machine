"""Reconstruct the finishing boards and their bills from the exported child grids."""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, product
from pathlib import Path
from struct import iter_unpack, unpack

if __package__:
    from .local_raises import shape
    from .price_rows import check_exports, read_graph, tables
else:
    from local_raises import shape
    from price_rows import check_exports, read_graph, tables


def children(groups, count):
    for n in range(count // 2 + 1):
        m = count - n
        if n == m:
            yield from combinations_with_replacement(groups[n], 2)
        else:
            yield from product(groups[n], groups[m])


def finishes(cards, height, limit):
    """Build unordered trees first. Missing cells propagate to the root."""
    groups = [[((0,), 1)], [((1,), 2)]] + [[] for _ in range(limit - 1)]
    for level in range(1, height + 1):
        wanted = defaultdict(list)
        for bit in ((1,) if level == height else (0, 1)):
            for load in range(bit, limit + 1):
                for (left, i), (right, j) in children(groups, load - bit):
                    key = (bit, min(i, j), max(i, j))
                    wanted[key].append((load, (bit, *sorted((left, right)))))
        count, = unpack('=I', cards.read(4))
        found = {}
        while count:
            batch = min(count, 65536)
            block = cards.read(batch * 16)
            if len(block) != batch * 16:
                raise ValueError('Truncated child grid')
            for bit, i, j, k in iter_unpack('=IIII', block):
                key = (bit, min(i, j), max(i, j))
                if key in wanted and (not i or not j or not k or found.setdefault(key, k) != k):
                    raise ValueError('Conflicting child addresses')
            count -= batch
        groups = [[] for _ in range(limit + 1)]
        for key, entries in wanted.items():
            for load, tree in entries:
                groups[load].append((tree, found.get(key, 0)))
    return groups


def endpoint(group, dist, lifts, quote):
    """No minimum over an empty list. A missing address is an error here."""
    if not group or any(not i for _, i in group):
        raise ValueError('Missing finish or address')
    costs = [(dist[i], lifts.get(t, 0)) for t, i in group]
    low = min(max(pair) for pair in costs)
    if low != quote:
        raise ValueError(('Wrong endpoint price', quote, low))
    return sum(d < quote for d, _ in costs)


def check(stock, cards, rows):
    from hashlib import sha256

    check_exports(stock, cards, rows)
    menu = Path(__file__).with_name(f'visit{stock}.txt')
    expected = {
        11: '0b6c57c4baeba0f4e02a947b79ab2a05dbc3815ad46ee660b0298e6ad8aba946',
        12: '4ea9e0c48a42ca8118bf884ccbf1f380b64777ac782430b133d7d004320ae9bc',
    }
    if sha256(menu.read_bytes()).hexdigest() != expected[stock]:
        raise ValueError('Changed price menu')
    prices = {}
    for line in menu.read_text().splitlines():
        if line.startswith('price '):
            _, price, key = line.split()
            if key in prices or int(price) <= 0:
                raise ValueError(line)
            prices[key] = int(price)
    with cards.open('rb') as f:
        groups = finishes(f, 5, max(map(len, prices)))
        f.seek(0)
        graph = read_graph(f)
    for n, group in enumerate(groups):
        print('candidates', n, len(group), 'addressed', sum(bool(i) for _, i in group))
        for _, i in group:
            if i and graph[i][:2] != (n, 1):
                raise ValueError(('wrong card', n, i))
    lifts = defaultdict(dict)
    with rows.open() as f:
        for line in f:
            if line.startswith('lift '):
                _, key, stage, board, amount = line.split()
                if key not in prices or int(stage) < 0 or int(stage) >= len(set(key)):
                    raise ValueError(line)
                if int(stage) == 0:
                    tree = shape(int(board, 16))
                    if tree in lifts[key]:
                        raise ValueError('Repeated correction')
                    lifts[key][tree] = int(amount)
    totals = Counter()
    for key, quote in prices.items():
        dist = tables(graph, stock, [int(i,16) for i in reversed(key)])[0]
        group = groups[len(key)]
        affected = endpoint(group, dist, lifts[key], quote)
        totals.update(schedules=1, checks=len(group), needed=int(affected>0), raised=affected)
    expected_totals = {
        11: dict(schedules=84, checks=315902, needed=66, raised=784),
        12: dict(schedules=72, checks=331792, needed=40, raised=40),
    }
    if dict(totals) != expected_totals[stock]:
        raise ValueError((stock, totals))
    return dict(totals)


if __name__ == '__main__':
    import argparse
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('stock', type=int, choices=(11, 12))
    cli.add_argument('cards', type=Path)
    cli.add_argument('rows', type=Path)
    args = cli.parse_args()
    print(args.stock, check(args.stock, args.cards, args.rows))
