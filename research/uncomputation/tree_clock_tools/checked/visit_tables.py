"""Read the exposed comparison data. No search or floor is supplied by Coq's input parser."""
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
CASES = {11: (369, 606, 84), 12: (344, 1910, 72)}


def check_output(stock, output, full_supply=False):
    prefix = "full" if full_supply else "visit"
    lines = [r for r in output.splitlines() if r.startswith(("offer ", "price "))]
    if lines != (HERE / f"{prefix}{stock}.txt").read_text().splitlines():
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


def direct_source(stock):
    """Compare all positive final loads, including the one-tick stronger control."""
    target = CASES[stock][0]
    count, cap = {11: (285, 251), 12: (751, 227)}[stock]
    entries = []
    seen = set()
    for line in (HERE / f"full{stock}.txt").read_text().splitlines():
        match = re.fullmatch(r"price ([1-9][0-9]{0,3}) ([1-9a-c]+)", line)
        if not match:
            raise ValueError(line)
        time, packed = match.groups()
        values = [int(c, 16) for c in reversed(packed)]
        if (max(values) > stock or len(values) > stock-2 or packed in seen
                or values != sorted(values, reverse=True) or int(time) > 1000):
            raise ValueError(line)
        seen.add(packed)
        entries.append(f"({time},[{';'.join(map(str, values))}])")
    if len(entries) != count:
        raise ValueError("missing full-supply prices")
    pieces = ["[" + ";".join(entries[i:i+10]) + "]" for i in range(0, count, 10)]
    menu = ";\n".join(pieces)
    return f"""From Coq Require Import List.
Require Import Drawer VisitBranch ch22_tree_floors.
Import ListNotations.
Definition menu : list ticket := concat [
{menu}].
Example enough : FullSupply.all_pairs 5 {stock} {target} menu 30=true.
Proof. vm_compute. reflexivity. Qed.
Example stronger_fails : FullSupply.all_pairs 5 {stock} {target+1} menu 30=false.
Proof. vm_compute. reflexivity. Qed.
Theorem minimum : lower 5 {stock} {cap} menu ->
 forall ms, legal 127 (heap_kids 127) {stock} empty ms ->
 run empty ms 0=true -> {target}<=length ms.
Proof. intro L. apply (FullSupply.direct 5 {stock} {target} menu 30 {cap} enough L). cbv;auto. Qed.
Print Assumptions minimum.
"""
