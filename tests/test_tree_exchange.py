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


def test_ladder_and_exchange_boundaries():
    # At a minimum stock S=h+d+2 outside the h+3 proof, any tree
    # too large to fit bodily permits the required ladder length.
    for h in [*range(2, 145), 133 + 2**136]:
        for d in range(0 if h < 5 else 1 if h < 7 else 2, 7):
            stock = h + d + 2
            for j in range(1, min(h, stock.bit_length()+2)):
                if 2**(j+1)-1 <= stock-1:
                    continue
                b, links = j-1, h-j
                free = stock-1-(links+1)
                assert free == b+d+1
                assert links <= 2**(free-1)
                assert j+d+1 + links == stock-1
    # Without the separate h+3 argument, a clean chain may be too long.
    h, d, j = 120, 1, 6
    assert 2**(j+1)-1 > h+d+1 and h-j > 2**(j-1+d)
