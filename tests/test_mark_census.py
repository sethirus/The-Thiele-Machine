"""Compare the symmetry calculation to literal boards without quotienting."""
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parents[1] / "research/uncomputation/tree_marks"


def literal(height, stock):
    size = 2**(height+1)-1
    sites = []
    for node in range(size):
        children = 0 if node >= size//2 else 3 << (2*node+1)
        sites.append((1 << node, children))

    def close(seeds):
        reached = set(seeds)
        todo = list(reached)
        while todo:
            board = todo.pop()
            for bit, children in sites:
                if board & children == children:
                    nxt = board ^ bit
                    if nxt not in reached and nxt.bit_count() <= stock:
                        reached.add(nxt)
                        todo.append(nxt)
        return reached

    free = close({0})
    paid = close({b ^ bit for b in free for bit, children in sites
                  if b & bit and b & children != children}) - free

    # Compare canonical forms as well as the number of labelled boards.
    def shape(b, i):
        if i >= size:
            return ()
        return (b >> i & 1, *sorted([shape(b, 2*i+1), shape(b, 2*i+2)]))

    return [f(boards) for f in (
        lambda bs: len({shape(b, 0) for b in bs}), len,
        lambda bs: sum(b & 1 for b in bs), lambda bs: int(1 in bs))
        for boards in (free, paid)]


def test_compare_all_small_boards(tmp_path):
    exe = tmp_path / "census"
    subprocess.run(["g++", "-std=c++17", "-O2", "-Wall", "-Wextra", "-Werror",
                    str(HERE / "census.cpp"), "-o", str(exe)], check=True)
    result = subprocess.check_output([exe, "--small"], text=True).splitlines()
    rows = (HERE / "census.txt").read_text().splitlines()
    assert result == [r for r in rows if int(r.split()[1]) <= 3]
    for row in result:
        s, h, *counts = map(int, row.split())
        assert counts == literal(h, s)


def test_reach_and_clean_are_separate():
    rows = [list(map(int, row.split())) for row in (HERE / "census.txt").read_text().splitlines()]
    assert [(s, h) for s, h, *_ in rows] == [(s, h) for s in range(3, 10) for h in range(1, s-1)]
    counts = {(s, h): r for s, h, *r in rows}
    assert counts[8, 6][-4:] == [0, 12_406_220, 0, 0]
    assert counts[9, 6][-4:] == [4_898_407_745, 1_286_560_133_155, 0, 1]
    assert counts[9, 7] == [466_725_768, 138_939_147, 9_939_250_720_809_909,
                            753_851_516_648_194, 0, 0, 0, 0]
