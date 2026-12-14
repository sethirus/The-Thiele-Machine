"""Propose a closed family of boards for a six-penny strip.

Bit zero in the diagram is the far end of the strip. A set of boards is
a pair of sets for the shorter strip, split on its last penny. Repeatedly
close each half under shorter moves and allow exchanges on a supported
last square. Coq checks every free move and the endpoints independently.
"""
from functools import cache


def strip_family(length, capacity):
    nodes = {}
    children = [(0, 0), None]

    def pair(width, left, right):
        if not left and not right:
            return 0
        key = (length - width, left, right)
        if key not in nodes:
            nodes[key] = len(children)
            children.append((left, right))
        return nodes[key]

    @cache
    def combine(width, a, b):
        if not a or a == b:
            return b
        if not b:
            return a
        l, r = children[a]
        x, y = children[b]
        return pair(width, combine(width-1, l, x), combine(width-1, r, y))

    @cache
    def trim(width, space, root):
        if space < 0 or not root:
            return 0
        if not width:
            return root
        l, r = children[root]
        return pair(width, trim(width-1, space, l), trim(width-1, space-1, r))

    def supported(width, space, root):
        if space < 0 or not root:
            return 0
        if not width:
            return root
        return pair(width, 0, trim(width-1, space-1, children[root][1]))

    @cache
    def close(width, space, root):
        if not root or not width:
            return root
        l, r = children[root]
        k = width - 1
        l, r = close(k, space, l), close(k, space-1, r)
        while True:
            r = close(k, space-1, combine(k, r, supported(k, space-1, l)))
            new = close(k, space, combine(k, l, supported(k, space, r)))
            if new == l:
                return pair(width, l, r)
            l = new

    empty = 1
    for i in range(1, length+1):
        empty = pair(i, empty, 0)
    root = close(length, capacity, empty)
    compact = {}

    @cache
    def emit(i, node):
        if node < 2:
            return node
        l, r = children[node]
        key = (i, emit(i+1, l), emit(i+1, r))
        return compact.setdefault(key, len(compact)+2)

    return compact, emit(0, root)


def generate_strip(output, emit_layer):

    nodes, root = strip_family(64, 6)
    with output.open("w", encoding="ascii") as out:
        print("""From Coq Require Import List Arith Bool.
Require Import ch22_toll LongBoard Shared.
Module SixtyFour <: Board.
Definition field := rev (seq 100 64).
Definition slots (_:nat) := 6.
Lemma order_ok : ordered field=true.
Proof. vm_compute;reflexivity. Qed.
End SixtyFour.
Module Six := Check SixtyFour.
Import Six.""", file=out)
        emit_layer(out, nodes, root, 6)
