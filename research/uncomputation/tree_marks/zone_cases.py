"""Emit Coq proofs of lower bounds for every measured clean budget."""
from itertools import product
import re
from pathlib import Path

from load import INF, load
from psi import psi_table

HERE = Path(__file__).resolve().parent


def coqlist(xs):
    return "[" + "; ".join(map(str, xs)) + "]"


def layers(h, stock, budget):
    """Candidate costs indexed by (cuts, nodes passed to the parent)."""
    current = {(0, 1): 0}
    tables = []
    for _ in range(1, h):
        nxt = {}
        for ((a, i), x), ((b, j), y) in product(current.items(), repeat=2):
            size = 1 + i + j
            for m, n, z in ((a + b, size, x + y),
                            (a + b + 1, 1, x + y + max(0, size - stock))):
                if m <= budget:
                    nxt[m, n] = min(z, nxt.get((m, n), z))
        tables.append(coqlist(f"row {m} {n} {z}" for (m, n), z in sorted(nxt.items())))
        current = nxt
    return coqlist(reversed(tables))


def theorem(prefix, h, s, xs):
    name = f"{prefix}_{h}_{s}"
    budget = len(xs)-1
    base = 2 * ((2 << h) - 1) - 1
    prices = coqlist(xs)
    return f"""Example {name} : forall m w, m <= {budget} ->
 gplay (tpreds {h}) {s} [] w m [1] ->
 {base} + 2 * nth m {prices} 0 <= length w.
Proof.
 apply (result {h} {s} {budget} {layers(h, s, budget)} {prices}).
 vm_compute. reflexivity.
Qed.
Print Assumptions {name}."""


def proofs():
    yield "From Coq Require Import List. Require Import ZoneCheck ch22_toll. Import ListNotations."
    count = finite = tight = 0
    data = load(HERE / "out4")
    for (h, s), rows in sorted(data.items()):
        budget = max(rows)
        xs = psi_table(h, s, budget)
        if sorted(rows) != list(range(budget + 1)):
            raise ValueError((h, s, rows.keys()))
        base = 2 * ((2 << h) - 1) - 1
        for m, x in enumerate(xs):
            count += 1
            t = rows[m]["clean"]
            if t < base + 2 * x:
                raise ValueError((h, s, m, t, x))
            finite += t < INF
            tight += t == base + 2 * x
        yield theorem("lower", h, s, xs)
    if (len(data), count, finite, tight) != (46, 225, 215, 115):
        raise ValueError((len(data), count, finite, tight))

    # Additional height-five intervals include stocks beyond the direct searches.
    intervals = (HERE / "h5_large_S_certified.txt").read_text().splitlines()
    if len(intervals) != 26:
        raise ValueError(len(intervals))
    n = hits = 0
    for stock, line in enumerate(intervals, 8):
        label, *entries = line.split()
        if int(label) != stock:
            raise ValueError(line)
        xs = psi_table(5, stock, len(entries)-1)
        for m, (x, entry) in enumerate(zip(xs, entries, strict=True)):
            match = re.fullmatch(r"(\d+):\[(\d+),(\d+|[?])\](=?)(?:x(\d+))?", entry)
            if not match:
                raise ValueError(entry)
            index, lo, hi, equal, observed = match.groups()
            if int(index) != m or int(lo) != 125 + 2*x or bool(equal) != (hi == lo):
                raise ValueError(entry)
            if hi != "?" and int(hi) < int(lo):
                raise ValueError(entry)
            if observed is not None and data[5, stock][m]["clean"] != int(observed):
                raise ValueError(entry)
            n += 1
            hits += bool(equal)
        yield theorem("interval", 5, stock, xs)
    if (n, hits) != (139, 76):
        raise ValueError((n, hits))


if __name__ == "__main__":
    print("\n".join(proofs()))
