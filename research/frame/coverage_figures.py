"""Figures the coverage reading found printed in the book with no register row behind them.

Each is recomputed here from scratch and the COVERAGE review replays this file.

1. Chapter 23 recap (monograph.tex, "On square 11 itself the fastest play goes from twenty moves
   to eighteen"): four pennies on the strip of chapter 22, fewest ticks until square 11 first
   holds a penny, with no marks and with one mark.
2. Chapter 16, boards that keep drawing new stops (point_at_handoff.tex): the halting reduction
   is proved in research/frame/DrawerHalting.v; compile it and check it is closed.
"""
import subprocess, sys, tempfile, shutil
from collections import deque
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
fails = []


def fewest(S, cap, marks, target):
    """Breadth-first search over (board, marks used). Square 0 is always held. A penny goes on
    square k only while square k-1 holds one; it comes off free while square k-1 holds one and
    otherwise costs a mark. Every move is one tick."""
    start = (0, 0)
    seen = {start}
    q = deque([(start, 0)])
    while q:
        (b, m), d = q.popleft()
        if b >> (target - 1) & 1:
            return d
        n = bin(b).count("1")
        for k in range(1, cap + 1):
            bit = 1 << (k - 1)
            left = k == 1 or b >> (k - 2) & 1
            if b & bit:
                nxt = (b ^ bit, m + (0 if left else 1))
            elif left and n < S:
                nxt = (b | bit, m)
            else:
                continue
            if nxt[1] <= marks and nxt not in seen:
                seen.add(nxt)
                q.append((nxt, d + 1))
    return None


# The model reproduces chapter 22's walls: four pennies reach 15 and not 16 with no mark,
# 19 and not 20 with one (row T3: 2^S - 1 + M 2^(S-2)).
if not (fewest(4, 20, 0, 15) and fewest(4, 20, 0, 16) is None
        and fewest(4, 20, 1, 19) and fewest(4, 20, 1, 20) is None):
    fails.append("walls of the strip model")
if (fewest(4, 16, 0, 11), fewest(4, 16, 1, 11)) != (20, 18):
    fails.append("square 11 with four pennies")
else:
    print("square 11, four pennies: 20 ticks with no mark, 18 with one")

with tempfile.TemporaryDirectory() as tmp:
    shutil.copy(ROOT / "research/frame/DrawerHalting.v", tmp)
    out = subprocess.run(["coqc", "-q", "DrawerHalting.v"], cwd=tmp, capture_output=True, text=True)
    if out.returncode or out.stdout.count("Closed under the global context") != 2:
        fails.append("DrawerHalting.v: " + out.stdout[-400:] + out.stderr[-400:])
    else:
        print("DrawerHalting.v: bounded_iff_runs_forever and least_drawer closed")

if fails:
    print("FAILED:", *fails, sep="\n  ")
    sys.exit(1)
print("coverage figures: ok")
