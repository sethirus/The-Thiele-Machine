"""Generate lower certificates. The Coq proof checks every retained pair and edge."""
from collections import deque, defaultdict
from pathlib import Path


CASES = ((3, 5, 2), (3, 6, 3), (4, 6, 2), (4, 7, 3), (4, 8, 5), (5, 8, 5))


def leaf_cards():
    return {1: (0, 0, [2]), 2: (1, 1, [1])}



def combine(rows, cap, history):
    """Keep child order. Colour using the arrival times under each stock.

    The proof does not trust this grouping, BFS, or the labels it emits.
    In particular, a single column can give a false shortcut at (3, 6).
    """
    def size(b, i, j):
        return b + rows[i][0] + rows[j][0]

    def successors(b, i, j):
        if rows[i][1] and rows[j][1]:
            yield 1 - b, i, j
        for x in rows[i][2]:
            yield b, x, j
        for y in rows[j][2]:
            yield b, i, y

    def search(limit):
        start = (0, 1, 1)
        distances = {start: 0}
        queue = deque([start])
        while queue:
            p = queue.popleft()
            for q in successors(*p):
                if q not in distances and size(*q) <= limit:
                    distances[q] = distances[p] + 1
                    queue.append(q)
        return distances

    layers = [search(k) for k in range(cap, max(0, cap-history), -1)]
    full = layers[0]
    keys, colour, outgoing = {}, {}, defaultdict(set)
    for p in full:
        key = size(*p), p[0], tuple(d.get(p) for d in layers)
        colour[p] = keys.setdefault(key, len(keys) + 1)
    for p in full:
        outgoing[colour[p]].update(colour[q] for q in successors(*p) if q in full)
    new = {idx: (n, b, sorted(outgoing[idx])) for (n, b, _), idx in keys.items()}
    return new, colour, {idx: d[0] for (_, _, d), idx in keys.items()}


def trie(data, render):
    if not data:
        return 'End'
    x = f'(Some {render(data[1])})' if 1 in data else 'None'
    left, right = {}, {}
    for k, v in data.items():
        if k != 1:
            (right if k % 2 else left)[k // 2] = v
    return f'(Node {x}\n{trie(left, render)} {trie(right, render)})'


def pos(i):
    return f'{i}%positive'


def row(data):
    n, b, edges = data
    return f'(Row {n} {"true" if b else "false"} [{";".join(map(pos,edges))}])'


def generate(directory, height, cap, history, *, exclude=False):
    g = leaf_cards()
    name = f'Lower{height}_{cap}'
    with (directory / (name + '.v')).open('w', encoding='utf-8') as stream:
        def put(line):
            print(line, file=stream)
        put('From Coq Require Import List PArith.\nRequire Import Fold.\nImport ListNotations.')
        put('Definition g0 := leaves.')
        put(f'Lemma l0 : valid 0 {cap} g0. Proof. apply base. Qed.')
        for k in range(1, height+1):
            g, colours, labels = combine(g, cap, 1 if k == height else history)
            print(f"Height {k}, {len(colours)} ordered lines, {len(g)} cards", flush=True)
            put(f'Definition g{k} : graph := {trie(g, row)}.')
            for bit in (0, 1):
                cells = defaultdict(dict)
                for (b, i, j), v in colours.items():
                    if b == bit:
                        cells[i][j] = v
                lower = trie(cells, lambda t: trie(t, pos))
                put(f'Definition t{k}_{bit} : grid := {lower}.')
            put(f'Lemma l{k} : valid {k} {cap} g{k}.')
            put(f'Proof. apply (together _ _ _ _ t{k}_0 t{k}_1 l{k-1}). vm_compute. reflexivity. Qed.')
        if exclude:
            put(f'Example no_hit : every (fun _ r => negb (marked r)) g{height}=true.')
            put('Proof. vm_compute. reflexivity. Qed.')
            put(f'Print Assumptions l{height}.')
            put('Print Assumptions no_hit.')
            return
        r = min(labels[i] for i, (_, b, _) in g.items() if b)
        c = min((labels[i] for i, (n, b, _) in g.items() if b and n == 1), default=None)
        print(f"Proposed lower bounds at height {height} in {cap} slots: {r}, {c}", flush=True)
        put(f'Definition labels : table nat := {trie(labels, str)}.')
        put(f'Theorem lower : bounds {height} {cap} {r} {"None" if c is None else f"(Some {c})"}.')
        put(f'Proof. apply (clock _ _ _ labels _ _ l{height}). vm_compute. reflexivity. Qed.')
        put('Print Assumptions lower.')

if __name__ == '__main__':
    import sys
    generate(Path.cwd(), *map(int, sys.argv[1:]))
