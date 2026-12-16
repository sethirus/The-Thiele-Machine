"""Read the exposed comparison data. No search or floor is supplied by Coq's input parser."""
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
CASES = {11: (369, 606, 84), 12: (344, 1910, 72)}


def check_output(stock, output):
    lines = [r for r in output.splitlines() if r.startswith(("offer ", "price "))]
    if lines != (HERE / f"visit{stock}.txt").read_text().splitlines():
        raise ValueError("visit search disagrees with the comparison replay")


def source(stock):
    target, count, prices = CASES[stock]
    rows = {"offer": [], "price": []}
    for line in (HERE / f"visit{stock}.txt").read_text().splitlines():
        match = re.fullmatch(r"(offer|price) ([0-9]+) ([1-9a-c]+)", line)
        if not match:
            raise ValueError(line)
        key, time, packed = match.groups()
        # As in the book, floor one is the low digit.
        values = [int(c, 16) for c in reversed(packed)]
        if max(values) > stock or len(values) > stock-2:
            raise ValueError(line)
        rows[key].append(f"({time},[{';'.join(map(str, values))}])")
    result = ["From Coq Require Import List.", "Require Import Drawer VisitPairs.",
              "Import ListNotations."]
    for kind, size in [("offer", count), ("price", prices)]:
        entries = rows[kind]
        if len(entries) != size:
            raise ValueError("missing comparison rows")
        pieces = ["[" + ";".join(entries[i:i+10]) + "]" for i in range(0, size, 10)]
        result.append(f"Definition {kind}s : list ticket := concat [\n" + ";\n".join(pieces) + "].")
    result.extend([f"Example passes : table {stock} prices {target} offers=true.",
                   "Proof. vm_compute. reflexivity. Qed.", "Print Assumptions passes."])
    return "\n".join(result) + "\n"
