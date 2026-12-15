"""Chapter 10. Every receiver report at width 0 to 5, then the general proof."""
from itertools import product
from pathlib import Path
import subprocess

import pytest


def reports(row, e, t):
    for picture in product((0, 1, None), repeat=len(row)):
        if picture.count(None) > e:
            continue
        if sum(y is not None and x != y for x, y in zip(row, picture)) <= t:
            yield picture


def test_all_pairs():
    for n in range(6):
        for e, t in product(range(n+1), repeat=2):
            candidates = {x: set(reports(x, e, t)) for x in product((0, 1), repeat=n)}
            for x, y in product(candidates, repeat=2):
                distance = sum(a != b for a, b in zip(x, y))
                assert candidates[x].isdisjoint(candidates[y]) == (distance > 2*t+e)
            if n == 2*t+e+1:
                for bit in (0, 1):
                    for r in candidates[(bit,)*n]:
                        assert (r.count(1) > r.count(0)) == bit
    # Same sight can come from either three-lamp word.
    for bit in (0, 1):
        assert (0, None, 1) in reports((bit,)*3, 1, 1)


@pytest.mark.per_test_timeout(120)
def test_width_and_simultaneous_change(tmp_path):
    root = Path(__file__).resolve().parents[1]
    for source, count in (("coq/kernel/nfi/UniversalCertificationCost.v", 1),
                          ("research/frame/Lamps.v", 4)):
        path = tmp_path / Path(source).name
        path.write_bytes((root / source).read_bytes())
        result = subprocess.check_output(["coqc", "-q", path.name], cwd=tmp_path, text=True)
        assert result.splitlines() == ["Closed under the global context"] * count
    subprocess.run(["coqchk", "-silent", "Lamps"], check=True, cwd=tmp_path)
