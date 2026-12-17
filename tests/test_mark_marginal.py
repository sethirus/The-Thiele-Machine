"""The finite scans and the two-endpoint implication have different scopes."""
from ast import literal_eval
from pathlib import Path
import subprocess
import sys

import pytest

HERE = Path(__file__).resolve().parents[1] / "research/uncomputation/tree_marks"


def test_marginals_do_not_subtract_impossible_entries(monkeypatch):
    monkeypatch.syspath_prepend(str(HERE))
    from check_marginal import INF, triples

    assert list(triples([INF, 723, 605, 487, 445])) == [1, 2]
    with pytest.raises(ValueError, match="Increasing saving"):
        list(triples([INF, 723, 605, 485]))
    with pytest.raises(ValueError, match="monotone"):
        list(triples([4, INF]))


def test_saved_mark_windows():
    result = subprocess.check_output([sys.executable, "-c",
        "from check_marginal import audit; print(audit())"], cwd=HERE, text=True)
    totals = literal_eval(result)
    assert totals["return tables"] == 232
    assert totals["budgets"] == 256
    assert totals["splits"] == 206
    assert totals["clean triples"] == 154
    assert totals["reach triples"] == 162
    assert totals["positive clean triples"] == 136
    assert totals["return triples"] == 447
