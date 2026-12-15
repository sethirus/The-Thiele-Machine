"""Guard the exploratory profile search separately from the Coq replay."""
from collections import deque
from itertools import product
from pathlib import Path
import shutil
import subprocess

import pytest

from research.uncomputation.tree_clock_tools.checked import try_profiles as profiles

ROOT = Path(__file__).resolve().parents[1]


def test_profiles_match_two_finger_grid():
    # Compute the whole grid independently. Compare walks with a dip, a
    # repeated maximum, or a return to zero, and test capacity separately.
    walks = [((0,), ())]
    for depth in range(6):
        for w, p in list(walks):
            if len(w) != depth + 1:
                continue
            for x in (w[-1]+1, w[-1]-1):
                if x >= 0:
                    walks.append((w+(x,), profiles.extend(p, x)))
    for (a, x), (b, y) in product(walks, repeat=2):
        best = {}
        for i, j in product(range(len(a)), range(len(b))):
            before = min(best.get((i-1, j), 100), best.get((i, j-1), 100))
            best[i, j] = max(a[i]+b[j], before if i+j else 0)
        limit = best[len(a)-1, len(b)-1]
        for s in (limit-1, limit):
            assert (max(a) <= s and max(b) <= s and profiles.fits(x, y, s)) == (s >= limit)


def test_search_matches_every_small_board():
    for height in (2, 3):
        size = 2**(height+1)-1
        for cap in range(1, 8):
            dist = {0: 0}
            queue = deque([0])
            while queue:
                board = queue.popleft()
                for i in range(size):
                    if 2*i+1 < size and (board >> (2*i+1)) & 3 != 3:
                        continue
                    other = board ^ (1 << i)
                    if other.bit_count() <= cap and other not in dist:
                        dist[other] = dist[board]+1
                        queue.append(other)
            visit = min((d for board, d in dist.items() if board & 1), default=None)
            assert profiles.explore(height, cap) == (visit, dist.get(1))


def test_nine_slot_witnesses():
    # Replay the two routes from the standalone formal file using 0-based
    # heap addresses. The lower bound needs the separate large certificate.
    text = (ROOT / 'research/uncomputation/tree_clock_tools/checked/Nine.v').read_text()
    for name, length in [('reach', 161), ('clean', 339)]:
        raw = text.split(f'Definition {name}5_9 : list nat := [')[1].split('].')[0]
        moves = [int(x) for x in raw.split(';')]
        assert len(moves) == length
        board = set()
        for v in moves:
            assert 0 <= v < 63
            assert v >= 31 or {2*v+1, 2*v+2} <= board
            board ^= {v}
            assert len(board) <= 9
        assert 0 in board
        if name == 'clean':
            assert board == {0}


@pytest.mark.coq
def test_same_endpoint_replacement(tmp_path):
    sources = ROOT / 'research/uncomputation/tree_clock_tools/checked'
    from research.uncomputation.tree_clock_tools.checked.certification import build_meter
    build_meter(tmp_path)
    for name, count in [('Weave.v', 3), ('Profile.v', 3)]:
        shutil.copyfile(sources / name, tmp_path / name)
        out = subprocess.check_output(['coqc', '-q', '-noglob', name],
                                      cwd=tmp_path, text=True)
        assert out.splitlines() == ['Closed under the global context'] * count
    subprocess.run(['coqchk', '-bytecode-compiler', 'yes', '-silent', 'Weave', 'Profile'],
                   cwd=tmp_path, check=True)
