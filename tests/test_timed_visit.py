"""Check the timed visit from the numbered clean walk and replay small heights."""
from pathlib import Path
import shutil
import subprocess

import pytest

ROOT = Path(__file__).resolve().parents[1]
VISIT = "research/uncomputation/tree_clock_tools/checked/TimedVisit.v"


@pytest.mark.per_test_timeout(120)
def test_timed_visit_kernel(tmp_path):
    from research.uncomputation.tree_clock_tools.checked.certification import build_meter

    build_meter(tmp_path)
    modules = ["UniversalCertificationCost"]
    for source, count in [("monograph/checks/ch22_tree_walk.v", 6), (VISIT, 3)]:
        path = Path(shutil.copy(ROOT / source, tmp_path))
        modules.append(path.stem)
        report = subprocess.check_output(["coqc", "-q", "-noglob", path.name],
                                         cwd=tmp_path, text=True)
        assert report.splitlines() == ["Closed under the global context"] * count
    subprocess.run(["coqchk", "-silent", *modules], cwd=tmp_path, check=True)


def test_visit_finishes():
    # Independently compute the foot from the height, then decompose the
    # remaining climb from its low end. Do not expand the enormous clocks.
    threshold = [0, 1, 5, 133, 133 + 2**136]
    full = []
    left = {}
    for h in range(134):
        d = next(i for i, limit in enumerate(threshold) if limit >= h+1)
        k = threshold[d-1]
        assert threshold[d] == k + 2**(k+d-1)
        n = h-k
        remaining = n
        lengths = []
        while remaining:
            power = remaining.bit_length()-1
            assert n+1+len(lengths)+power+1 <= h+d
            lengths.append(3**power)
            remaining -= 2**power
        assert len(lengths) == n.bit_count()
        assert 2*sum(lengths) < 3**n.bit_length()
        left[h] = h+d-(n+1+len(lengths))
        if not left[h]:
            full.append(h)
    assert full == [0, 4, 132]
    assert [left[h] for h in (131, 132, 133)] == [1, 0, 136]


@pytest.mark.per_test_timeout(240)
def test_parent_visit_kernel(tmp_path):
    from research.uncomputation.tree_clock_tools.checked.certification import build_meter
    from research.uncomputation.tree_clock_tools.checked.check_ten import FLOORS, compile_module

    build_meter(tmp_path)
    modules = ["UniversalCertificationCost"]
    for name, n in [(FLOORS.stem, 8), ("TreeView", 2), ("Fold", 2), ("Crossing", 1),
                    ("Recover", 1), ("Watch", 1), ("Exchange", 10), ("ParentVisit", 3)]:
        modules.append(compile_module(tmp_path, name, n))
    subprocess.run(["coqchk", "-bytecode-compiler", "yes", "-silent", *modules],
                   cwd=tmp_path, check=True)


def test_smallest_stocks_and_times():
    # Independent toggle BFS. A visit can end with other nodes occupied.
    def distances(height, stock):
        level, seen = {0}, {0}
        visit = None
        steps = 0
        while level:
            if visit is None and any(board & 1 for board in level):
                visit = steps
            if 1 in level:
                return visit, steps
            following = set()
            for node in range(2**(height+1)-1):
                kids = 0 if node >= 2**height-1 else 3 << (2*node+1)
                for board in level:
                    if board & kids == kids:
                        after = board ^ (1 << node)
                        if after.bit_count() <= stock and after not in seen:
                            following.add(after)
            level = following
            seen.update(level)
            steps += 1
        return visit, None

    for h, stock, t, n in [(0, 1, 1, 5), (1, 3, 3, 17), (2, 4, 10, 53)]:
        assert distances(h, stock-1)[0] is None
        assert distances(h+1, stock+1)[1] is None
        assert distances(h, stock)[0] == t
        assert distances(h+1, stock+2)[1] == n
        assert t < n < 6*t
