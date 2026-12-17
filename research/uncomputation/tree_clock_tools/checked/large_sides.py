"""Ordered child cards and peak labels for the ten- and eleven-place height-six trees."""
from collections import defaultdict

if __package__:
    from . import grid_code
    from .make_bounds import combine, leaf_cards, pos, row, trie
    from .nine_slots import branch
    from .photographs import generate_slips
else:
    import grid_code
    from make_bounds import combine, leaf_cards, pos, row, trie
    from nine_slots import branch
    from photographs import generate_slips

PARTS = {10: 12, 11: 28}
HEADER = "From Coq Require Import List PArith.\nRequire Import Fold.\nImport ListNotations.\n"


def divide(cells, bit, parts):
    """Factor the final grid by row so the Coq parser fits in memory."""
    refs = {}
    used = [0] * len(parts)
    for i, values in sorted(cells.items(), key=lambda t: -len(t[1])):
        name = f"r{bit}_{i}"
        part = min(range(len(parts)), key=used.__getitem__)
        data = trie(values, pos)
        parts[part].append(f"Definition {name} : table positive := {data}.")
        used[part] += len(data)
        refs[i] = name
    return trie(refs, str)


def sides(directory, stock):
    parts = [[] for _ in range(PARTS[stock])]
    imports = "Require Import " + " ".join(f"G{i}" for i in range(PARTS[stock])) + "."
    lines = [HEADER, imports, "Definition g0 := leaves.",
             grid_code.leaf(stock) if stock == 11 else f"Lemma l0 : valid 0 {stock} g0. Proof. apply base. Qed."]
    g = leaf_cards()
    for k in range(1, 6):
        g, grid, _ = combine(g, stock, stock - (3 if k < 5 else 6))
        print(k, len(g), len(grid), flush=True)
        lines.append(f"Definition g{k} : graph := {trie(g, row)}.")
        for bit in (0, 1):
            cells = defaultdict(dict)
            for (b, i, j), a in grid.items():
                if b == bit:
                    cells[i][j] = a
            data = divide(cells, bit, parts) if k == 5 else trie(cells, lambda t: trie(t, pos))
            lines.append(f"Definition t{k}_{bit} : grid := {data}.")
        if stock == 11:
            lines.append(grid_code.level(stock, k))
        else:
            lines.append(f"Lemma l{k} : valid {k} {stock} g{k}.")
            lines.append(f"Proof. apply (together _ _ _ _ t{k}_0 t{k}_1 l{k-1}). vm_compute. reflexivity. Qed.")
    for i, group in enumerate(parts):
        (directory / f"G{i}.v").write_text(HEADER + "\n".join(group) + "\n", encoding="utf-8")
    lines.append("Print Assumptions l5.")
    if stock == 11:
        lines.append(grid_code.card_range(len(g)))
    (directory / f"Sides{stock}.v").write_text("\n".join(lines) + "\n", encoding="utf-8")
    return g


def update_three(profile, n):
    kept = tuple(max(n, h) for h in profile[:min(n, 3)])
    return kept + (n,) * (n - len(kept))


def generate(directory, stock):
    graph = sides(directory, stock)
    paths = branch(graph, update_three)
    print("Slips", sum(map(len, paths.values())), flush=True)
    generate_slips(directory, stock, {i: tuple(ps.items()) for i, ps in paths.items()})
    slips = directory / f"Slips{stock}.v"
    slips.write_text(slips.read_text().replace(f"Below{stock}.", f"Sides{stock}."), encoding="utf-8")
    return graph, paths
