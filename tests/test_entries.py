"""Count every phase pattern directly, including different safe labels."""
from fractions import Fraction as Q

import pytest


@pytest.mark.parametrize("n", range(5))
@pytest.mark.parametrize("p", (Q(0), Q(1, 4), Q(1, 2), Q(3, 4), Q(1)))
def test_noise_on_entries(n, p):
    width = 2**n
    patterns = [(mask, p**mask.bit_count() * (1-p)**(n-mask.bit_count()))
                for mask in range(width)]
    assert sum(prob for _, prob in patterns) == 1

    def factor(x, y):
        signs = [(-1)**((x & mask).bit_count() + (y & mask).bit_count())
                 for mask, _ in patterns]
        return sum(sign * prob for sign, (_, prob) in zip(signs, patterns))

    # A uniform superposition of the safe and the whole memory has all
    # entries equal to 1/(2*width), including ties between safe labels.
    before = after = Q()
    for i in range(2*width):
        for j in range(2*width):
            x, y = i % width, j % width
            q = factor(x, y)
            assert q == (1-2*p)**(x ^ y).bit_count()
            if x == y:
                assert q == 1
                continue
            if p == Q(1, 2):
                assert q == 0
            before += Q(1, (2*width)**2)
            after += (q / (2*width))**2
    assert before == 1-Q(1, width)
    assert before-after >= 4*p*(1-p)*before
    if n == 1:
        assert before-after == 4*p*(1-p)*before


@pytest.mark.parametrize("mutation", ["missing", "extra", "duplicate", "assumption"])
def test_channel_reports(mutation):
    from research.frame.check_entries import entry_reports

    lines = [f"'Entries.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
             for name in ("positive", "entry", "square", "fair", "lost")]
    entry_reports("\n".join(lines))
    bad = {"missing": lines[1:], "extra": lines + [lines[0]],
           "duplicate": lines[:4] + [lines[1]],
           "assumption": lines[:4] + [lines[4].replace("Quot.sound", "sorryAx")]}
    with pytest.raises(ValueError, match="phase entry"):
        entry_reports("\n".join(bad[mutation]))
