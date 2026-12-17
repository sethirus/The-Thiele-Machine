"""Keep the two conditional conclusions and the active question separate."""
import pytest

from research.frame.record_sources import hierarchy


def test_source_changes(monkeypatch):
    hierarchy.sources()
    monkeypatch.setitem(hierarchy.PAGES, 9, "unconditional collapse")
    with pytest.raises(ValueError, match="Cook receipt"):
        hierarchy.sources()


def test_no_blank_or_admitted_hierarchy(monkeypatch):
    for bad in ("", "'FixedLevel.fixed' depends on axioms: [sorryAx]"):
        monkeypatch.setattr(hierarchy, "check_output", lambda *a, **k: bad)
        with pytest.raises(ValueError, match="assumptions"):
            hierarchy.proof()
