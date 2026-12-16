"""Test the constrained endpoint independently of the split proof."""
from functools import lru_cache
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def test_filling_a_branch_and_the_jump(tmp_path):
    exe = tmp_path / "clock"
    source = ROOT / "research/uncomputation/tree_clock.cpp"
    subprocess.run(["g++", "-O3", "-std=c++17", str(source), "-o", exe], check=True)

    @lru_cache(None)
    def search(h, s):
        line = subprocess.check_output([str(exe), str(h), str(s)], text=True)
        counts = tuple(map(int, line.split("reach_at_most ")[1].split()))
        assert len(counts) == s
        assert counts[-1] == int(re.search(r" reach (-?\d+)", line)[1])
        assert counts[0] == int(re.search(r" clean (-?\d+)", line)[1])
        return counts

    assert search(5, 7)[-1] == -1
    for h, s, first, second, expected in [
        (2, 4, 5, 4, 10), (3, 5, 17, 11, 29), (4, 6, 53, 30, 84),
        (5, 8, 115, 74, 190), (6, 9, 339, 191, 531),
    ]:
        assert search(h-1, s)[0] == first
        assert search(h-1, s-1)[-2] == second
        assert first + second + 1 == expected
        if h < 6:
            assert search(h, s)[-1] == expected

    # Height five requires a separate argument. Its right branch can
    # reach in six places, leaving two. Using all seven and ignoring
    # the final load would incorrectly give 179.
    assert search(4, 6)[-1] == 84
    assert search(4, 7)[-1] == 63
    # The first nontrivial jump. At height zero the saving is zero.
    assert search(4, 7)[0] - search(4, 8)[0] == 40
    assert [search(j, 7)[0] - search(j, 8)[0] for j in (1, 2, 3)] == [0, 0, 2]
    # One extra place at height three actually defeats the split.
    assert search(3, 6)[-1] == 24
    assert search(2, 6)[0] + search(2, 5)[-2] + 1 == 26
