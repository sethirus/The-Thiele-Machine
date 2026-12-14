"""Lower certificates for the two unmarked jobs on 127 nodes in nine slots."""
from collections import defaultdict, deque

if __package__:
    from .make_bounds import combine, leaf_cards, pos, row, trie
    from .photographs import generate_slips
    from .try_profiles import dominates
else:
    from make_bounds import combine, leaf_cards, pos, row, trie
    from photographs import generate_slips
    from try_profiles import dominates


def sides(directory):
    """Keep separate arrival times in nine, eight and seven places at height five."""
    g = leaf_cards()
    with (directory / "Sides.v").open("w") as stream:
        def put(text):
            print(text, file=stream)
        put("From Coq Require Import List PArith.\nRequire Import Fold.\nImport ListNotations.")
        put("Definition g0 := leaves.")
        put("Lemma l0 : valid 0 9 g0. Proof. apply base. Qed.")
        for k in range(1, 6):
            g, grid, _ = combine(g, 9, 6 if k < 5 else 3)
            print(k, len(g), len(grid), flush=True)
            put(f"Definition g{k} : graph := {trie(g, row)}.")
            for bit in (0, 1):
                cells = defaultdict(dict)
                for (b, i, j), v in grid.items():
                    if b == bit:
                        cells[i][j] = v
                put(f"Definition t{k}_{bit} : grid := {trie(cells, lambda t: trie(t, pos))}.")
            put(f"Lemma l{k} : valid {k} 9 g{k}.")
            put(f"Proof. apply (together _ _ _ _ t{k}_0 t{k}_1 l{k-1}). vm_compute. reflexivity. Qed.")
        put("Print Assumptions l5.")
    return g, len(grid)


def update(profile, n):
    """Only the first two peaks survive. Later entries get a discount."""
    kept = tuple(max(h, n) for h in profile[:min(n, 2)])
    return kept + (n,) * (n - len(kept))


def branch(graph, advance=update):
    paths = {i: {} for i in graph}
    paths[1][()] = 0
    queue = deque([(1, ())])
    while queue:
        i, p = queue.popleft()
        t = paths[i].get(p)
        if t is None:
            continue
        for j in graph[i][2]:
            n = graph[j][0]
            if not n:
                continue
            q = advance(p, n)
            options = paths[j]
            if any(dominates(a, q) for a in options):
                continue
            for a in [a for a, d in options.items() if d == t+1 and dominates(q, a)]:
                del options[a]
            options[q] = t+1
            queue.append((j, q))
    return paths


def tally(graph, paths):
    marked = [(p, t) for i, ps in paths.items() if graph[i][1] for p, t in ps.items()]
    rates = tuple(min(t for p, t in marked if len(p) <= 7 and p[0] <= a
                      and (len(p) == 1 or p[1] <= b))
                  for a, b in ((9, 9), (8, 9), (9, 7), (8, 7)))
    return len(graph), sum(map(len, paths.values())), min(p[0] for p, _ in marked), rates


def generate(directory):
    graph, lines = sides(directory)
    paths = branch(graph)
    print("Ordered lines, cards, slips, least first high and prices",
          lines, *tally(graph, paths), flush=True)
    generate_slips(directory, 9, {i: tuple(ps.items()) for i, ps in paths.items()})
    # The slips here use the height-five child graph instead of the height-four
    # graph associated with the earlier photograph certificates.
    slips = directory / "Slips9.v"
    slips.write_text(slips.read_text().replace("Below9.", "Sides."), encoding="utf-8")
