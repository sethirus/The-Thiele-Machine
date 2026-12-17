"""Keep a mapped proof source distinct from a completed review."""
import pytest

from scripts import proof_links as proof


def test_book_and_research_sources_have_live_review_ids():
    rows = {p: (kind, ids) for p, kind, ids in proof.links(proof.gate.ROOT)}
    for name, (_, ids) in proof.EXAMPLES.items():
        assert rows[name] == ("supplement", ids)
    kind, ids = rows[proof.FRAME + "TwoBudgets.lean"]
    assert kind == "dependency" and "SYNTHESIS" in ids
    assert "MARK-ONE" in rows[proof.gate.MARKS + "FirstSplit.v"][1]


@pytest.mark.parametrize("where", ["research", "monograph/checks"])
@pytest.mark.parametrize("ext", ["v", "lean"])
def test_new_proof_files_are_visible_and_unassigned_ones_fail(tmp_path, where, ext, monkeypatch):
    path = tmp_path / where / "New" / ("New." + ext)
    path.parent.mkdir(parents=True)
    path.touch()
    third_party = path.parent / ".lake" / path.name
    third_party.parent.mkdir()
    third_party.touch()
    assert list(proof.sources(tmp_path)) == [path.relative_to(tmp_path).as_posix()]
    monkeypatch.setattr(proof.gate, "inventory", lambda _: {})
    monkeypatch.setattr(proof.gate, "REVIEWS", {})
    monkeypatch.setattr(proof, "SUPPLEMENTS", {})
    with pytest.raises(ValueError, match="unmapped .*New"):
        list(proof.links(tmp_path))


def test_stale_and_unknown_links_fail(tmp_path, monkeypatch):
    monkeypatch.setattr(proof.gate, "inventory", lambda _: {"BUILD": None})
    monkeypatch.setattr(proof.gate, "REVIEWS", {})
    monkeypatch.setattr(proof, "SUPPLEMENTS", {"research/Gone.v": ("BUILD", "FICTION")})
    with pytest.raises(ValueError, match="unknown IDs .*FICTION.*missing .*Gone"):
        list(proof.links(tmp_path))
