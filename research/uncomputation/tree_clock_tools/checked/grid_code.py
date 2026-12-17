"""Emit the functional form of each ordered grid, preserving the original join test."""


def leaf(stock):
    return f"""Require Import GridCode.
Definition code0 := GridCodeProof.leaf.
Lemma named0 : GridCodeProof.indexed 0 {stock} g0 code0.
Proof. apply GridCodeProof.start. Qed.
Lemma l0 : valid 0 {stock} g0.
Proof. exact (GridCodeProof.sound _ _ _ _ named0). Qed."""


def level(stock, k):
    return f"""Definition code{k} := GridCodeProof.parent t{k}_0 t{k}_1 code{k-1}.
Lemma named{k} : GridCodeProof.indexed {k} {stock} g{k} code{k}.
Proof. apply (GridCodeProof.combine _ _ _ _ t{k}_0 t{k}_1 _ named{k-1}).
  vm_compute. reflexivity. Qed.
Lemma l{k} : valid {k} {stock} g{k}.
Proof. exact (GridCodeProof.sound _ _ _ _ named{k}). Qed."""


def card_range(count):
    # Binary comparison avoids constructing a unary natural for every row.
    return f"""Lemma card_range : every (fun i _=>Pos.ltb i {count+1}%positive) g5=true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions named5.
Print Assumptions card_range."""


def example():
    """A small five-level projection for the quick kernel replay."""
    from collections import defaultdict
    if __package__:
        from .make_bounds import combine, leaf_cards, trie, pos, row
    else:
        from make_bounds import combine, leaf_cards, trie, pos, row

    lines = ["From Coq Require Import List PArith.",
             "Require Import Fold Raised IndexCards. Import ListNotations.",
             "Definition g0:=leaves.", leaf(5)]
    graph = leaf_cards()
    for k in range(1, 6):
        graph, grid, _ = combine(graph, 5, 3)
        lines.append(f"Definition g{k}:graph:={trie(graph, row)}.")
        for bit in (0, 1):
            cells = defaultdict(dict)
            for (b, i, j), v in grid.items():
                if b == bit:
                    cells[i][j] = v
            data = trie(cells, lambda t: trie(t, pos))
            lines.append(f"Definition t{k}_{bit}:grid:={data}.")
        lines.append(level(5, k))
    lines += [card_range(len(graph)),
              "Definition good:=Encoder.to_board _ _ _ _ _ named5 card_range.",
              "Print Assumptions good.",
              # This grid still represents the empty pair. Both leaf exits are missing.
              "Definition only_empty : grid := Node (Some (Node (Some xH) End End)) End End.",
              "Example no_exit : join 5 g0 g1 only_empty t1_1=false.",
              "Proof. vm_compute. reflexivity. Qed.",
              f"Example short_range : every (fun i _=>Pos.ltb i {len(graph)}%positive) g5=false.",
              "Proof. vm_compute. reflexivity. Qed."]
    return "\n".join(lines) + "\n"
