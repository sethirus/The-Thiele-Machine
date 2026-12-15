"""Rebuild the classical coupling route from source and check its axiom reports."""
import os
import sys
from itertools import zip_longest
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from .check_two_budgets import ESTIMATE, THEOREMS
else:
    from check_two_budgets import ESTIMATE, THEOREMS

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / "monograph/checks/lean"

# The Lean job applies the pinned quantumInfo-ci.patch before lake build.
# Lake reports the modified checkout on stderr. It is never an axiom report.
PATCH_NOTICE = (f"warning: quantumInfo: repository '{LEAN / '.lake/packages/quantumInfo'}' "
                "has local changes")

CHECKS = {
    **{name: {name: " ".join(THEOREMS[name])}
       for name in (*ESTIMATE, "Spill", "PairTest")},
    "TwoBudgets": {"TwoBudgets": "tilt mirror accumulate spill logarithmic upper"},
    "TwoWires": {"TwoWires": "codewords norm involution forward reverse distinct"},
    "Tilt": {"Tilt": "test"},
    "OrbitCoins": {
        "PairLaw": "quadratic small large",
        "Cells": "rows cols valid couple",
        "Prefix": "factor law range_half price",
        "Leaf": "rows cols valid bound",
    },
    "OrbitPairs": {
        "BranchLaw": "earlier chain rows cols",
        "BranchCost": "expand next_bound",
        "Couple": "start step",
        "Paid": "cell row",
        "Seen": "positive entropy compare",
        "Wide": "select event",
    },
    "OrbitWords": {
        "CubeLaw": "move cube",
        "Chance": "permute product unit event",
        "OrbitMap": "same average expect",
        "OrbitTest": "lifted cost event",
        "Unequal": "unique upper low fail",
    },
    "OrbitSpaces": {"Slips": "carry complete", "Drawers": "join back' act ranks"},
    "OrbitPiles": {
        "Families": "total prob outside bound",
        "Piles": "readout exact_loss account",
        "Ticket": "entry sort",
        "Tickets": "fee bill signed",
        "SpareTicket": "rest pay",
        "PileLoss": "tangent charge",
        "Packet": "paid layer",
    },
    "OrbitClock": {"Tuesdays": "step clock", "Fraction": "cap"},
    "OrbitWeights": {
        "Signed": "normalize packet cost exact empty",
        "PositiveDay": "wash covers sum before budget cost missing build",
    },
    "OrbitReserve": {"OrbitReserve": "nonneg gaps room missing selected from_readings"},
    **{name: {name: " ".join(THEOREMS[name])}
       for name in ("Labels", "Parallel", "Cut", "Margin", "Fresh", "Majority", "Vote")},
    "OrbitReadings": {
        "ReadWeights": "twice pointwise read",
        "ReadDrawers": "mass build",
    },
    "OrbitSigns": {
        "OrbitSigns": "change self undo entry product channel ordinary against fair",
        "Moving": "self_inv noise wash reference sampled",
    },
    "Bank": {"Bank": " ".join(THEOREMS["Bank"])},
    "OrbitDrawers": {
        "Divide": "parts current earlier family separates",
        "Double": "twice action shifted chain normalized exchange",
        "Tally": "test_shift pass reads resolve",
        "Meet": "average together one ceiling",
    },
    "OrbitException": {
        "TwoCode": "frame columns unit factor table first",
        "TwoFlip": "change shifted renamed second distinct example_fails",
    },
    **{name: {name: " ".join(THEOREMS[name])}
       for name in ("Move", "Store", "Round", "Guarantee", "Attain")},
    "OrbitVote": {
        "FourWay": "twice order product unit compatible",
        "FourBase": "packed packed_table initial",
        "FourShift": "update square expand slip",
        "FourMove": "carry order",
        "FourMix": "keep flip both noise control every",
        "FourAttain": "sealed finite lower asymptotic",
    },
}


def verify_report(module, result, expected):
    diagnostics = result.stderr or ""
    if diagnostics:
        print(diagnostics, file=sys.stderr, end="")
        if diagnostics.splitlines() != [PATCH_NOTICE]:
            raise RuntimeError(f"Unexpected diagnostic for {module}: {diagnostics}")
    lines = result.stdout.splitlines()
    if not result.returncode and lines == expected:
        return
    # The first mismatched line is often behind many successful axiom reports.
    # Make it visible to the GitHub problem matcher even without raw log access.
    mismatch = next(((n, want, got) for n, (want, got) in
                     enumerate(zip_longest(expected, lines), 1) if want != got), None)
    if mismatch:
        n, want, got = mismatch
        excerpt = " ".join(lines[n - 1:n + 6])[:1200]
        print(f"error: {module} report {n}, expected {want!r}, got {got!r}. {excerpt}",
              file=sys.stderr, flush=True)
    else:
        print(f"error: Lean exited {result.returncode} after {module}", file=sys.stderr, flush=True)
    raise RuntimeError(f"Unexpected proof report for {module}:\n" + result.stdout)


def main():
    with TemporaryDirectory(prefix="orbit-check-") as tmp:
        for module, groups in CHECKS.items():
            expected = []
            for namespace, names in groups.items():
                for name in names.split():
                    theorem = f"{namespace}.{name}"
                    axioms = ("[Quot.sound]" if theorem == "Moving.self_inv"
                              else "[propext, Quot.sound]" if theorem in {
                                  "Unequal.unique", "FourWay.twice", "FourWay.order"}
                              else "[propext, Classical.choice, Quot.sound]")
                    expected.append(f"'{theorem}' depends on axioms: {axioms}")
            result = subprocess.run(
                ["lake", "env", "lean", "--root", str(HERE),
                 "-o", str(Path(tmp) / f"{module}.olean"), str(HERE / f"{module}.lean")],
                cwd=LEAN, env=dict(os.environ, LEAN_PATH=tmp),
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
            )
            verify_report(module, result, expected)
            print(f"{module} checked {len(expected)} reports.", flush=True)
    print("Checked the commuting phase ceiling, matching vote and two-wire exception.")


if __name__ == "__main__":
    main()
