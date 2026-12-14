"""Generate the tables for the last root placement, without trusting the search.

We use the ordered grid for Fold.together. Every row chosen by the search
is independently checked by Quick.inspect_ok, both ways along every edge.
Join.joint_ok tests the child pairs, including the separate return budget.
"""
from collections import defaultdict
from pathlib import Path

if __package__:
    from .make_bounds import combine, leaf_cards, pos, row, trie
    from .try_profiles import branch_paths, step
else:
    from make_bounds import combine, leaf_cards, pos, row, trie
    from try_profiles import branch_paths, step

CASES = {10: (140, 295), 11: (125, 261), 12: (116, 241)}


def with_slips(graph, cap):
    paths = branch_paths(graph, cap)
    ids, grid = {}, {}
    for (b, i, j), slips in paths.items():
        n = int(b) + graph[i][0] + graph[j][0]
        key = n, b, tuple(sorted(slips.items()))
        label = ids.setdefault(key, len(ids)+1)
        grid[b, i, j] = grid[b, j, i] = label
    arcs = defaultdict(set)
    for key in paths:
        arcs[grid[key]].update(grid[v] for v in step(graph, *key) if v in grid)
    cards = {k: (n, b, sorted(arcs[k])) for (n, b, _), k in ids.items()}
    slips = {k: r for (_, _, r), k in ids.items()}
    return cards, grid, slips


def generate_child(directory, cap):
    graph = leaf_cards()
    with (directory / f"Below{cap}.v").open("w", encoding="utf-8") as stream:
        def put(text):
            print(text, file=stream)

        put("From Coq Require Import List PArith.\nRequire Import Fold.\nImport ListNotations.")
        put("Definition g0 := leaves.")
        put(f"Lemma l0 : valid 0 {cap} g0. Proof. apply base. Qed.")
        for k in range(1, 5):
            if k == 4:
                graph, grid, labels = with_slips(graph, cap)
            else:
                graph, grid, _ = combine(graph, cap, cap)
            put(f"Definition g{k} : graph := {trie(graph, row)}.")
            for bit in (0, 1):
                cells = defaultdict(dict)
                for (b, i, j), v in grid.items():
                    if b == bit:
                        cells[i][j] = v
                put(f"Definition t{k}_{bit} : grid := {trie(cells, lambda t: trie(t, pos))}.")
            put(f"Lemma l{k} : valid {k} {cap} g{k}.")
            put(f"Proof. apply (together _ _ _ _ t{k}_0 t{k}_1 l{k-1}). vm_compute. reflexivity. Qed.")
        put("Print Assumptions l4.")
    return labels


def generate_slips(directory, cap, labels):
    # Share repeated slips to reduce source size. Missing codes resolve to
    # a real ticket which must still pass the entire checker.
    tickets = {}
    for paths in labels.values():
        for ticket in paths:
            tickets.setdefault(ticket, len(tickets)+1)

    def codes(paths):
        ids = (pos(tickets[t]) for t in sorted(paths, key=lambda x: x[1]))
        return "(map decode [" + ";".join(ids) + "])"

    def render(ticket):
        p, d = ticket
        return f"(T {d} [" + ";".join(map(str, p)) + "])"

    with (directory / f"Slips{cap}.v").open("w", encoding="utf-8") as stream:
        def put(text):
            print(text, file=stream)

        put(f"From Coq Require Import List PArith.\nRequire Import Fold Crossing Below{cap}.\nImport ListNotations.")
        put("Definition pool : table ticket := " + trie({v:k for k,v in tickets.items()}, render) + ".")
        put("Definition decode i := match get pool i with Some x=>x | None=>T 0 [] end.")
        put("Definition routes : sheet := " + trie(labels, codes) + ".")


def generate(directory: Path, cap: int):
    visit, clean = CASES[cap]
    labels = generate_child(directory, cap)
    print(f"{cap} places, {len(labels)} cards and {sum(map(len, labels.values()))} slips", flush=True)
    generate_slips(directory, cap, labels)
    (directory / f"FastCheck{cap}.v").write_text(
        f"Require Import Fold Crossing Quick Below{cap} Slips{cap}.\n"
        "Lemma routes_ok : ready g4 routes. Proof. apply inspect_ok. vm_compute. reflexivity. Qed.\n"
        "Print Assumptions routes_ok.\n", encoding="utf-8")
    (directory / f"CheckMeet{cap}.v").write_text(
        f"Require Import Fold Crossing Join Below{cap} Slips{cap}.\n"
        f"Lemma coupled : meet g4 routes {cap} {visit} {clean}.\n"
        "Proof. apply joint_ok. vm_compute. reflexivity. Qed.\n"
        "Print Assumptions coupled.\n", encoding="utf-8")
