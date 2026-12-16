"""Make sure a change to the actual table prompts a new sensitivity review."""
import pytest
from research.frame import check_completion_pass as review
from scripts import check_closure as gate


def test_thermal_comparisons_are_bound_to_the_printed_inputs():
    text = (gate.ROOT / "monograph/monograph.tex").read_text(encoding="utf-8")
    review.printed_units(text)
    for old in ("0.71", "0.03", "0.05", "1.45", "0.35", "0.53", "0.005", "0.78"):
        with pytest.raises(ValueError):
            review.printed_units(text.replace(old, "999"))
    assert "research/frame/Precision.lean" in gate.REVIEWS["L-73"].files
    assert {"HEAT", "L-73g"}.isdisjoint(review.replay())
