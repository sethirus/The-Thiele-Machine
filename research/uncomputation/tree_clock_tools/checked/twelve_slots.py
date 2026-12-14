"""Ordered height-six grid for twelve places. Two extra columns split
some ties between positions with the same ordinary arrival distances.
The proofs check every legal transition irrespective of the grouping.
"""
from collections import defaultdict, deque
from heapq import heappop, heappush

if __package__:
    from .large_sides import HEADER, divide
    from .make_bounds import combine, leaf_cards, pos, row, trie
    from .nine_slots import branch
    from .photographs import generate_slips
else:
    from large_sides import HEADER, divide
    from make_bounds import combine, leaf_cards, pos, row, trie
    from nine_slots import branch
    from photographs import generate_slips

GRID_MODULES = 96
OFFER_MODULES = 16


def extra_columns(rows, height):
    """Use a head start at four, and a change of budget at five."""
    if height not in (4, 5):
        raise ValueError("only heights four and five use extra columns")

    def load(state):
        b, i, j = state
        return b + rows[i][0] + rows[j][0]

    def edges(state):
        b, i, j = state
        if rows[i][1] and rows[j][1]:
            yield 1 - b, i, j
        for x in rows[i][2]:
            yield b, x, j
        for y in rows[j][2]:
            yield b, i, y

    def search(supply, seeds=((0, 1, 1),)):
        dist = dict.fromkeys(seeds, 0)
        pending = deque(dist)
        while pending:
            p = pending.popleft()
            for q in edges(p):
                if q not in dist and load(q) <= supply:
                    dist[q] = dist[p] + 1
                    pending.append(q)
        return dist

    times = {n: search(n) for n in range(12, 3 if height == 4 else 6, -1)}
    full = times[12]
    if height == 4:
        extra = search(10, (p for p in full if load(p) <= 1))
    else:
        # Switch from nine to six at any photograph with at most three
        # down. Each source pays the cost of reaching it before the cut.
        extra = {p: t for p, t in times[9].items() if load(p) <= 3}
        queue = []
        for p, t in extra.items():
            heappush(queue, (t, p))
        while queue:
            t, p = heappop(queue)
            if t != extra[p]:
                continue
            for q in edges(p):
                if load(q) <= 6 and (q not in extra or t + 1 < extra[q]):
                    extra[q] = t + 1
                    heappush(queue, (t + 1, q))

    keys, grid, arcs = {}, {}, defaultdict(set)
    columns = (*times.values(), extra)
    for p in full:
        key = load(p), p[0], tuple(d.get(p) for d in columns)
        grid[p] = keys.setdefault(key, len(keys) + 1)
    for p in full:
        arcs[grid[p]].update(grid[q] for q in edges(p) if q in full)
    cards = {i: (n, b, sorted(arcs[i])) for (n, b, _), i in keys.items()}
    return cards, grid


def sides(directory):
    stock = 12
    parts = [[] for _ in range(GRID_MODULES)]
    imports = "Require Import " + " ".join(f"G{i}" for i in range(GRID_MODULES)) + "."
    lines = [HEADER, imports, "Definition g0 := leaves.",
             f"Lemma l0 : valid 0 {stock} g0. Proof. apply base. Qed."]
    g = leaf_cards()
    for k in range(1, 6):
        if k < 4:
            g, grid, _ = combine(g, stock, 9)
        else:
            g, grid = extra_columns(g, k)
        print(k, len(g), len(grid), flush=True)
        lines.append(f"Definition g{k} : graph := {trie(g, row)}.")
        for bit in (0, 1):
            cells = defaultdict(dict)
            for (b, i, j), a in grid.items():
                if b == bit:
                    cells[i][j] = a
            data = divide(cells, bit, parts) if k == 5 else trie(cells, lambda t: trie(t, pos))
            lines.append(f"Definition t{k}_{bit} : grid := {data}.")
        lines.append(f"Lemma l{k} : valid {k} {stock} g{k}.")
        lines.append(f"Proof. apply (together _ _ _ _ t{k}_0 t{k}_1 l{k-1}). vm_compute. reflexivity. Qed.")
    for i, group in enumerate(parts):
        (directory / f"G{i}.v").write_text(HEADER + "\n".join(group) + "\n", encoding="utf-8")
    lines.append("Print Assumptions l5.")
    (directory / f"Sides{stock}.v").write_text("\n".join(lines) + "\n", encoding="utf-8")
    return g


def update_four(profile, n):
    kept = tuple(max(n, h) for h in profile[:min(n, 4)])
    return kept + (n,) * (n - len(kept))


def generate(directory):
    graph = sides(directory)
    paths = branch(graph, update_four)
    print("Slips", sum(map(len, paths.values())), flush=True)
    generate_slips(directory, 12, {i: tuple(ps.items()) for i, ps in paths.items()})
    slips = directory / "Slips12.v"
    slips.write_text(slips.read_text().replace("Below12.", "Sides12."), encoding="utf-8")
    split_offers(directory)
    return graph, paths


def split_offers(path):
    """Factor the 12-slot ticket tree into subtrees at depth four.

    Check literal reconstruction before handing the result to Coq.
    The checker still traverses the whole reconstructed tree.
    """
    import re

    header = ("From Coq Require Import List PArith.\n"
              "Require Import Fold Crossing.\nImport ListNotations.\n")
    raw = (path / "Slips12.v").read_text()
    pool, data = raw.split("Definition routes : sheet := ")
    pool = "Definition pool" + pool.split("Definition pool")[1]
    (path / "SlipPool.v").write_text(header + pool)
    names = []
    brackets = re.compile(r"[()]")

    def partition(pos, depth):
        if not depth:
            if not data.startswith("(Node ", pos):
                raise ValueError("missing subtree")
            start = pos
            balance = 0
            for m in brackets.finditer(data, pos):
                balance += 1 if m[0] == "(" else -1
                if balance == 0:
                    pos = m.end()
                    break
            else:
                raise ValueError("unbalanced sheet")
            name = f"Offers{len(names)}"
            names.append(name)
            variable = f"part{len(names)}"
            (path / (name + ".v")).write_text(
                header + f"Require Import SlipPool.\nDefinition {variable} : sheet := "
                + data[start:pos] + ".\n")
            return variable, pos
        if not data.startswith("(Node ", pos):
            raise ValueError("unexpected top row")
        end = data.index("\n", pos)
        left, mid = partition(end + 1, depth - 1)
        right, last = partition(mid + 1, depth - 1)
        if data[mid] != " " or data[last] != ")":
            raise ValueError("unexpected sheet format")
        return data[pos:end] + "\n" + left + " " + right + ")", last + 1

    root, end = partition(0, 4)
    if data[end:] != ".\n" or len(names) != OFFER_MODULES:
        raise ValueError("Unexpected suffix or subtree count")
    bodies = {}
    for i, name in enumerate(names, 1):
        bodies[f"part{i}"] = (path / (name + ".v")).read_text().split(" : sheet := ")[1][:-2]
    if re.sub(r"part[0-9]+", lambda m: bodies[m[0]], root) + ".\n" != data:
        raise ValueError("Reassembled offers differ from the generated sheet")
    (path / "Split12.v").write_text(
        header + "Require Import SlipPool " + " ".join(names) +
        ".\nDefinition routes : sheet := " + root + ".\n")
