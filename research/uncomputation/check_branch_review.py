"""Recheck the branching note, including the printed numbered witnesses."""
from pathlib import Path
import os
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
if __package__:
    from . import branch_boards as boards, tree_mixture_path as paths
else:
    import branch_boards as boards
    import tree_mixture_path as paths

CASES = [
    ("tree2", 4, 0, 10, None, None), ("tree2", 4, 1, 10, 15, 15),
    ("tree2", 5, 0, 9, 17, 17), ("tree2", 5, 1, 9, 13, 13),
    ("pyramid3", 5, 0, 17, None, None), ("pyramid3", 5, 1, 15, 27, 27),
    ("hybrid9", 4, 1, 14, None, 25), ("hybrid10", 4, 1, 16, None, 27),
    ("tree3", 5, 0, 29, None, None), ("tree3", 5, 1, 25, 41, 41),
    ("tree3", 6, 0, 24, 53, 51),
]


def require(test, message):
    if not test:
        raise ValueError(message)


def numbered(graph, slots, marks, text):
    rows = [set() for _ in range(slots)]
    for tick, move in enumerate(text.split(), 1):
        i = ord(move[0]) - ord("A")
        require(0 <= i < slots, "slot")
        if move[1:] == "-":
            require(rows[i] and marks > 0, "empty or unpaid wipe")
            marks -= 1
            rows[i].clear()
        else:
            j = int(move[1:])-1
            require(0 <= j < len(graph), "unknown vertex")
            for parent in graph[j]:
                require(any(k != i and r == {parent} for k, r in enumerate(rows)),
                        f"missing control at {tick}")
            rows[i] ^= {j}
        require(sum(len(r) > 1 for r in rows) <= 1 and max(map(len, rows)) <= 2, "mixtures")
    require(marks == 0 and [r for r in rows if r] == [{len(graph)-1}], "dirty or wrong result")


def small():
    text = (HERE / "branching-results.md").read_text()
    plays = re.findall(r"```text\n(.*?)```", text, re.S)
    require(list(map(lambda x: len(x.split()), plays)) == [25, 51], "printed lengths")
    numbered(boards.binary_tree(2) + [(6,), (7,)], 4, 1, plays[0])
    numbered(boards.binary_tree(3), 6, 0, plays[1])
    expected = []
    for name, slots, marks, visit, clean, mix in CASES:
        for mode, finish in (("pennies", clean), ("mix", mix)):
            expected.append(f"{name} {slots} {marks} {mode} {visit} {finish}")
    actual = subprocess.check_output([sys.executable, "branch_boards.py"], cwd=HERE, text=True)
    require(actual.splitlines() == expected, "changed reach or return distance")


def large():
    with tempfile.TemporaryDirectory(prefix="branch-") as tmp:
        exe = Path(tmp) / "path"
        subprocess.run(["g++", "-O3", "-std=c++17", str(HERE/"tree_penny_path.cpp"),
                        "-o", exe], check=True)
        for h, dist, raw, reduced in [(3, 53, 9212, 540), (4, 155, 2564375, 14094)]:
            trial = subprocess.check_output([exe, str(h), str(h+3), "--compare"], text=True)
            require(trial.splitlines() == [
                f"numbered boards: moves={dist} search records={raw}",
                f"mirror classes: moves={dist} search records={reduced}"], "mirror comparison")
        for h, dist in ((4, 155), (5, 429)):
            slots = h+3
            data = subprocess.check_output([exe, str(h), str(slots)], text=True)
            moves = list(map(int, data.split()))
            require(len(moves) == dist, "penny optimum")
            board = 0
            needs = paths.tree(h)
            for j in moves:
                require(0 <= j < len(needs) and needs[j] & board == needs[j], "illegal lift or placement")
                board ^= 1 << j
                require(board.bit_count() <= slots, "overflow")
            require(board == 1, "penny cleanup")
            mixed = paths.shorten(moves, h, slots)
            require(mixed and len(mixed) == dist-2, "mixed upper bound")
            paths.replay(mixed, needs, slots)


if __name__ == "__main__":
    require(__debug__ and not os.environ.get("PYTHONOPTIMIZE"), "assertions required")
    small()
    large()
    subprocess.run([sys.executable, "tree_clock_tools/checked/check_swaps.py"], cwd=HERE,
                   check=True)
    print("BRANCH")
