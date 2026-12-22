"""Figures the coverage reading found printed in the book with no register row behind them.

Each is recomputed here from scratch and the COVERAGE review replays this file.

1. Chapter 22 closing summary (monograph.tex, "On square 11 itself the fastest play goes from twenty moves
   to eighteen"): four pennies on the strip of chapter 22, fewest ticks until square 11 first
   holds a penny, with no marks and with one mark.
2. Workings, second part, "Turn the tree around" (tree_swaps.tex): on the fifteen-place tree with five
   pennies and no marks, the numbers of boards first reached on ticks 0..29, and the two boards
   holding the root on tick 29.
3. research/frame/growth/row_play.md, the two four-place desks: the shut entry's updates
   u -> max(u, 1 + u/2) and u -> u + 1/2 from u = 1 give largest row sums 2^(t+1) - 1 and
   2^t (1 + t/2) after clearing denominators; the first stays below two after dividing by 2^t.
4. Chapter 16, boards that keep drawing new stops (point_at_handoff.tex): the halting reduction
   is proved in research/frame/DrawerHalting.v; compile it and check it is closed.
5. research/uncomputation/tree-clock.md, "Against the known constructions": the planner column
   (17, 57, 173, 523, 1,375) and the planner's reach (11, 29, 88, 230, 689). The planner,
   research/uncomputation/tree_schedule.py, was kept out of this release at f2cf798 and is read
   from commit be7a112, fetched from the repository's remote when the clone is shallow.
6. research/uncomputation/tree-clock.md, the search table: reach, clean and boards visited for
   every row that research/uncomputation/tree_clock.cpp finishes in under a minute (height 5
   with up to ten slots). The four larger rows are run statistics and are not rerun here.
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
# The note on Kralovic in the second part of Workings: S pennies reach S(S+1)/2 at Turing's pace 2N-S (row T8), so the
# play and its reverse clear that strip in 4N-2S moves, more than his binom(S,2) floor at k=2.
for S in range(2, 6):
    N = S * (S + 1) // 2
    if fewest(S, N + 1, 0, N) != 2 * N - S or not S * (S - 1) // 2 < N:
        fails.append(f"Turing pace with {S} pennies")
if (fewest(4, 16, 0, 11), fewest(4, 16, 1, 11)) != (20, 18):
    fails.append("square 11 with four pennies")
else:
    print("square 11, four pennies: 20 ticks with no mark, 18 with one")



def first_reached(places, S):
    """Boards first reached on each tick, numbering the tree 1..places with children 2v, 2v+1.
    A leaf moves freely; any other place needs both children held (no marks)."""
    leaves = places // 2 + 1
    seen = {frozenset()}
    layer, counts, roots = [frozenset()], [1], []
    while layer:
        new = []
        for b in layer:
            for v in range(1, places + 1):
                if v < leaves and not (2 * v in b and 2 * v + 1 in b):
                    continue
                c = b - {v} if v in b else (b | {v} if len(b) < S else None)
                if c is not None and c not in seen:
                    seen.add(c)
                    new.append(c)
        if not new:
            break
        counts.append(len(new))
        roots.append(sum(1 for c in new if 1 in c))
        layer = new
    return counts, roots


PRINTED = [1, 8, 28, 60, 102, 168, 144, 244, 116, 240, 114, 234, 96, 192, 92, 258, 84, 222, 104,
           180, 52, 178, 68, 64, 4, 4, 8, 50, 10, 22]
counts, roots = first_reached(15, 5)
if counts[:30] != PRINTED or any(roots[:28]) or roots[28] != 2:
    fails.append("tree_swaps board counts")
else:
    print("fifteen-place tree, five pennies: printed board counts and two root boards at tick 29")

from fractions import Fraction
first = second = Fraction(1)
for t in range(1, 41):
    first, second = max(first, 1 + first / 2), second + Fraction(1, 2)
    if not (first * 2**t == 2**(t + 1) - 1 and second * 2**t == 2**t * (1 + Fraction(t, 2))
            and first < 2):
        fails.append(f"row play at t={t}")
        break
else:
    print("row play: row sums 2^(t+1)-1 and 2^t(1+t/2) through t=40")

with tempfile.TemporaryDirectory() as tmp:
    shutil.copy(ROOT / "research/frame/DrawerHalting.v", tmp)
    out = subprocess.run(["coqc", "-q", "DrawerHalting.v"], cwd=tmp, capture_output=True, text=True)
    if out.returncode or out.stdout.count("Closed under the global context") != 2:
        fails.append("DrawerHalting.v: " + out.stdout[-400:] + out.stderr[-400:])
    else:
        print("DrawerHalting.v: bounded_iff_runs_forever and least_drawer closed")

PLANNER_COMMIT = "be7a112f3bd6c06a2aac1cbe481067c4c578009f"
PLANNER_FILE = PLANNER_COMMIT + ":research/uncomputation/tree_schedule.py"
with tempfile.TemporaryDirectory() as tmp:
    src = subprocess.run(["git", "show", PLANNER_FILE], cwd=ROOT, capture_output=True, text=True)
    if src.returncode:  # a shallow clone: fetch that one commit
        subprocess.run(["git", "fetch", "-q", "--depth=1", "origin", PLANNER_COMMIT], cwd=ROOT,
                       capture_output=True, text=True)
        src = subprocess.run(["git", "show", PLANNER_FILE], cwd=ROOT, capture_output=True, text=True)
    if src.returncode:
        fails.append("planner: commit " + PLANNER_COMMIT + " is not in this clone's history")
    else:
        (Path(tmp) / "tree_schedule.py").write_text(src.stdout)
        probe = ("import tree_schedule as t\n"
                 "for h in range(2, 7):\n"
                 "    print(len(t.plan(h, h + t.d_of(h))), len(t.oracle_play(h, h - 1 + t.d_of(h + 1))))\n")
        out = subprocess.run([sys.executable, "-I", "-c", "import sys; sys.path.insert(0, '.')\n" + probe],
                             cwd=tmp, capture_output=True, text=True)
        got = [tuple(map(int, line.split())) for line in out.stdout.splitlines()]
        if got != [(17, 11), (57, 29), (173, 88), (523, 230), (1375, 689)]:
            fails.append(f"planner columns: {got} {out.stderr[-300:]}")
        else:
            print("planner (" + PLANNER_COMMIT[:7] + "): clean 17, 57, 173, 523, 1375; reach 11, 29, 88, 230, 689")

TABLE = [(1, 3, 3, 5, 6), (2, 4, 10, -1, 20), (2, 5, 9, 17, 38), (3, 5, 29, -1, 197),
         (3, 6, 24, 53, 584), (3, 7, 23, 45, 903), (4, 6, 84, -1, 4185), (4, 7, 63, 155, 17112),
         (4, 8, 54, 115, 45129), (4, 9, 53, 105, 98837), (5, 8, 190, 429, 826432),
         (5, 9, 161, 339, 3406088), (5, 10, 140, 295, 12042209)]
with tempfile.TemporaryDirectory() as tmp:
    exe = Path(tmp) / "tree_clock"
    built = subprocess.run(["g++", "-O2", "-o", str(exe), str(ROOT / "research/uncomputation/tree_clock.cpp")],
                           capture_output=True, text=True)
    if built.returncode:
        fails.append("tree_clock.cpp: " + built.stderr[-300:])
    else:
        for h, S, reach, clean, boards in TABLE:
            words = subprocess.run([str(exe), str(h), str(S)], capture_output=True, text=True).stdout.split()
            got = {words[i]: words[i + 1] for i in range(0, 10, 2)}
            if (int(got["reach"]), int(got["clean"]), int(got["boards"])) != (reach, clean, boards):
                fails.append(f"tree search at height {h}, {S} slots: {got}")
                break
        else:
            print(f"tree search: reach, clean and boards visited match {len(TABLE)} printed rows")

if fails:
    print("FAILED:", *fails, sep="\n  ")
    sys.exit(1)
print("coverage figures: ok")
