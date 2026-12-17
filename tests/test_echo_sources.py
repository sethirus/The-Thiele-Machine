"""Regression checks for the limited December literature search."""
import pytest

from scripts import check_echo_sources as search


def test_filter():
    assert search.related("Memory depth", "of a quantum system")
    assert search.related("A related result", "compare 2610.26228")
    assert search.related("An ECHO   state", "under quantum depolarization")
    assert search.related("Physical reservoir", "quantum memory")
    assert not search.related("Reservoir memory", "a classical model")
    assert not search.related("A quantum state", "a storage model")
    assert len(search.EXPECTED) == 29
    assert search.FIRST in search.EXPECTED


def test_corrupt_snapshot_is_not_an_empty_result(tmp_path):
    (tmp_path / next(iter(search.FILES))).write_bytes(b"")
    with pytest.raises(ValueError, match="Archive file differs"):
        search.scan(tmp_path)
