"""Check the printed clean walk without using the search's board codes."""
import pytest

from research.frame import check_overlap


def test_clean_chain():
    moves = (check_overlap.HERE / "overlap.md").read_text().split("```text")[1].split("```")[0].split()
    check_overlap.witness(moves, target="D")
    with pytest.raises(ValueError, match="wrong target row"):
        check_overlap.witness(moves, target="B")
    # Row permutations preserve the instruction bill and permissions.
    check_overlap.witness([x.translate(str.maketrans("ABCDE", "CDEAB")) for x in moves])
    # Cut after the apparent answer has appeared and even become a singleton.
    with pytest.raises(ValueError, match="wrong clean endpoint"):
        check_overlap.witness(moves[:37])


@pytest.mark.parametrize("prefix, reason", [
    ("A1 A2", "missing key at tick 2"),
    ("A1 B2 B1 C3", "missing key at tick 4"),
    ("A1 B2 A1 A3 A1 B1", "overlapping pairs at tick 6"),
])
def test_invalid_shortcuts(prefix, reason):
    with pytest.raises(ValueError, match=reason):
        check_overlap.witness(prefix.split())


def test_assumptions_fail_closed(monkeypatch, tmp_path):
    def report(*args, **kwargs):
        return "Closed under the global context\nAxioms:\nbridge\n"

    monkeypatch.setattr(check_overlap.subprocess, "check_output", report)
    with pytest.raises(ValueError, match="Unexpected proof report"):
        check_overlap.reports(["proof"], tmp_path, ["Closed under the global context"])
