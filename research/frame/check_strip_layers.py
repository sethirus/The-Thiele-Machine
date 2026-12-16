"""Recompute whole distance lists and the larger marked XOR searches."""
from itertools import accumulate
from math import comb
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
SPEC = "X:thiele_machine_math_spec:spec:"
BOARDS = {(3, 2, 12): 182, (5, 1, 40): 63212, (6, 2, 96): 20643473, (7, 0, 127): 427562462}
XOR = {(2, 20): [13, 47, 91, 123, 155, 187, 219],
       (3, 24): [886, 8258, 35222, 108274, 279482, 668874],
       (4, 30): [1683569, 52288017]}


def prices(s, m):
    # Iterate the sorted union to a fixed point. An unknown step costs more
    # than all known steps. Each pass fixes at least the next entry.
    prev = [1]
    all_steps = [1]
    for _ in range(2, s+1):
        here = []
        for _pass in range(len(prev)+1):
            here = sorted(prev + [x+y for x, y in zip(here, prev)])
        if here != sorted(prev + [x+y for x, y in zip(here, prev)]):
            raise ValueError("Inconsistent sum list")
        all_steps.extend(here)
        extra = [2] + prev[1:]
        prev = here
    return sorted(all_steps + extra*m)


def verify_strip(report):
    expected = []
    for (s, budget, length), count in BOARDS.items():
        for m in range(budget+1):
            costs = prices(s, m)
            end = (1 << s)-1 + (m << (s-2))
            pace = s*(s+1)//2 + (s-1)*m
            four = comb(s+1, 3) + s + (comb(s-1, 2)+1)*m
            if (len(costs) != end or sum(c <= 2 for c in costs) != pace
                    or sum(c <= 4 for c in costs) != four):
                raise ValueError("Width or price multiplicity")
            expected.append([s, m, count, *accumulate(costs), *([-1]*(length-end))])
    if [list(map(int, row.split())) for row in report.splitlines()] != expected:
        raise ValueError("Mismatch in distance layers")
    if [sum(prices(s, 0)) for s in range(2, 8)] != [4, 13, 38, 109, 302, 833]:
        raise ValueError("Unmarked wall times")
    if [sum(prices(6, m)[:60]) for m in (0, 8)] != [264, 114]:
        raise ValueError("Square 60")


def verify_xor(s, n, report):
    lines = []
    for m, count in enumerate(XOR[s, n]):
        far = (1 << s)-1 + (((m+1) << (s-2)) if m else 0)
        lines.append(f"registers {s}, squares {n}, marks {m}: farthest answer held whole = {far}"
                     f"   (boards so far {count})")
    if report.splitlines() != lines:
        raise ValueError("Incorrect XOR layer")


def replay():
    with tempfile.TemporaryDirectory(prefix="layers-") as tmp:
        exe = Path(tmp) / "search"
        for src in ("research/frame/strip_layers.cpp", "monograph/checks/ch22_xor_search.cpp"):
            subprocess.run(["g++", "-std=c++17", "-O3", str(ROOT / src), "-o", exe], check=True)
            if src.endswith("strip_layers.cpp"):
                verify_strip(subprocess.check_output([exe], text=True))
            else:
                for (s, n), counts in XOR.items():
                    report = subprocess.check_output([exe, str(s), str(n), str(len(counts)-1)],
                                                     text=True)
                    verify_xor(s, n, report)
    return tuple(SPEC + x for x in ("wall-prior", "staircase", "mixing-scope"))


if __name__ == "__main__":
    print(*replay(), sep="\n")
