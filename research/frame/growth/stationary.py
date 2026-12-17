"""Compare the three normalizations for two-ticket arrival lists."""
import argparse
import json
from fractions import Fraction
from math import gcd
from pathlib import Path

from ..button_room import Desk
from ..record_sources.verify import check_files

SOURCES = {
    "tree": ("google-deepmind/formal-papers", "6fbdced1be1cb1154052f19f5ca64052e32dc819",
             "PaperLib/Probability/MarkovChain/OcinneidePerturbation.lean", {
                 275: "f r = r", 296: "∏ x ∈ univ.erase r", 309: "IsInArborescence",
                 529: "isStationaryMeasure_treeWeightSum", 553: "treeWeightSum_pos_of_isIrreducible",
                 618: "stationary_eq_treeWeightSum_div", 619: "IsIrreducible",
                 620: "IsProbDist", 621: "π r = treeWeightSum"}),
    "sand": ("sagemath/sage", "6a8ccf05caaac271b2da4cbd3f5403535e0292e6",
             "src/sage/sandpiles/sandpile.py", {
                 1955: "left_kernel", 2015: "nonnegative generator", 2016: "Laplacian",
                 2020: "s.laplacian().left_kernel()", 2021: "Integer Ring", 2023: "[14  5  8]"}),
}


def sources(online=False):
    data = json.loads(Path(__file__).with_suffix(".json").read_text(encoding="utf8"))
    check_files(data, online, SOURCES)


def cutoff(p):
    """Cycle with one redirected arc, returning a full Desk instance."""
    if type(p) is not int or p < 0:
        raise ValueError("Expected a nonnegative integer")
    n = p+4
    arcs = [((i+1) % n, (i+2) % n) for i in range(n)]
    arcs[-1] = (n-2, 1)
    buttons = tuple(tuple(n if i == b else b if b in arcs[i] else i
                          for i in range(n)) + (n,) for b in range(n))
    return Desk(n+1, frozenset(range(n+1)), buttons, (2,)*n)


def choices(desk):
    """Recover the walk from actual instructions, rejecting other models."""
    n = desk.n-1
    if desk.starts != frozenset(range(n+1)) or desk.tickets != (2,)*n:
        raise ValueError("Expected all starts and one two-ticket button per open place")
    if any(f[n] != n or f[b] != n or any(f[x] not in (x, b) for x in range(n) if x != b)
           for b, f in enumerate(desk.buttons)):
        raise ValueError("Not an arrival-list button")
    walk = tuple(tuple(b for b, f in enumerate(desk.buttons) if f[x] == b) for x in range(n))
    if any(len(pair) != 2 for pair in walk):
        raise ValueError("Each source must occur twice")
    return walk


def minor(matrix, root):
    """Principal cofactor by exact elimination. No spanning-tree enumeration."""
    a = [[Fraction(x) for j, x in enumerate(row) if j != root]
         for i, row in enumerate(matrix) if i != root]
    det = Fraction(1)
    for j, row in enumerate(a):
        if not row[j]:
            # A singular leading block in this reduced out-Laplacian
            # contains a closed class which cannot reach the chosen root.
            return 0
        det *= row[j]
        for other in a[j+1:]:
            if other[j]:
                factor = other[j]/row[j]
                for t in range(j, len(a)):
                    other[t] -= factor*row[t]
    if det.denominator != 1:
        raise ArithmeticError("Nonintegral cofactor")
    return det.numerator


def trees(desk):
    walk = choices(desk)
    matrix = [[2*(i == j) - (j in row) for j in range(len(walk))]
              for i, row in enumerate(walk)]
    counts = tuple(minor(matrix, i) for i in range(len(matrix)))
    if not min(counts):
        raise ValueError("The walk must be strongly connected")
    return counts


def budgets(desk):
    a = trees(desk)
    return Fraction(max(a), min(a)), max(a)//gcd(*a)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--online", action="store_true")
    sources(parser.parse_args().online)
    for p in (0, 1, 2, 6, 18):
        fractional, integer = budgets(cutoff(p))
        print(f"{p+5} places. Fractional {fractional}, integer {integer}.")
