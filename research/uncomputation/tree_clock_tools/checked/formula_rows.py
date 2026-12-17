"""Turn archived concrete plays into inputs to Terms.four.

The parser and the split need no trust. Coq independently checks four
legal walks, both clean endpoints, the same board on the other branch
and the sum at each height against an explicit lower-bound premise.
"""
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROWS = [(2, 5, 5, 5, 6, 17), (3, 6, 15, 17, 20, 53),
        (4, 7, 45, 53, 56, 155), (5, 8, 115, 155, 158, 429),
        (6, 10, 295, 339, 366, 1001), (7, 11, 783, 1001, 1004, 2789)]


def read(name, source):
    text = (HERE / source).read_text()
    match = re.search(rf"Definition {name} : list nat := \[([^]]+)\]", text)
    return [int(i) for i in match[1].split(";")]


def parts(h, stock):
    if h == 2:
        return [[1, 2, 0, 2, 1]] * 2 + [[1, 2, 0]] * 2
    if h == 7:
        def meeting(s):
            def child(right, xs):
                return [i + ((1 + right) << ((i+1).bit_length()-1)) for i in xs]
            return (child(0, read(f"clean5_{s}", "CleanSeven.v"))
                    + child(1, read(f"part{s}", "CleanSeven.v")) + [0])
        return [read("clean6_11", "Eleven.v"), read("clean6_10", "Both.v"),
                meeting(10), meeting(9)]
    walk = read(f"clean{h}_{stock}", "Both.v" if h == 6 else "Small.v")
    cut = walk.index(0)
    paths = []
    for side in (1, 2):
        for leg in (walk[:cut], walk[:cut:-1]):
            path = []
            for v in leg:
                index = v + 1
                depth = index.bit_length() - 2
                if (index >> depth) == side + 1:
                    path.append(index - (side << depth) - 1)
            paths.append(path)
    return paths


def source():
    lines = ["From Coq Require Import List.", "Require Import Formula Savings.",
             "Import ListNotations Trade Terms."]
    for h, s, a, b, joint, total in ROWS:
        paths = parts(h, s)
        for name, steps in zip("ABXY", paths):
            lines.append(f"Definition {name}{h} : list nat := ["
                         + ";".join(map(str, steps)) + "].")
        lines += [f"Theorem row{h} : (forall n, clean {h} {s} n -> {total}<=n) ->",
                  f" formula {h-1} {s-2} {a} {b} {joint} {total}.",
                  f"Proof. apply (four _ _ _ _ _ _ A{h} B{h} X{h} Y{h});"
                  "vm_compute;reflexivity. Qed.", f"Print Assumptions row{h}."]
    return "\n".join(lines) + "\n"
