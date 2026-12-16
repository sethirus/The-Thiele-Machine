"""Circular order checks and rejection of incomplete counts."""
import pytest

from research.uncomputation.algebraic import three_reads as tr


def test_circle():
    assert not tr.cover()
    assert tr.canonical("bcabcabca") == tr.canonical("xyzxyzxyz"[::-1])
    assert not tr.possible("000111222")
    for order in tr.EXCLUSIONS:
        assert tr.cover(set(tr.EXCLUSIONS) - {order})


def test_replay_counts():
    header = "40320 permutations, 763 nonidentity involutions, 40110 triples, 33 orbits"
    rows = [header, *(f"{w} {n} {m}" for w, (n, m) in tr.EXCLUSIONS.items())]
    text = "\n".join(rows)
    tr.check_result(text)
    for bad in ("\n".join(rows[:-1]), text.replace("3768796296", "3768796295"),
                text + "\nnonidentity", text.replace("012301230123", "012031203123")):
        with pytest.raises(ValueError):
            tr.check_result(bad)
