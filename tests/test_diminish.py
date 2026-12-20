"""The first mark comparison: proved statements against the measured rows."""
import importlib.util
from pathlib import Path

HERE = Path(__file__).resolve().parents[1] / "research/uncomputation/tree_marks"


def load():
    spec = importlib.util.spec_from_file_location("check_diminish", HERE / "check_diminish.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def test_measured_rows_agree():
    assert load().data() == 31


def test_statements_are_the_ones_described():
    text = (HERE / "Diminish.v").read_text()
    assert "0<h -> 2<=s -> targets h s -> 2*a+1<=3*s ->" in text
    assert " t1-t2 <= t0-t1." in text
    assert "4*length (root::a++b)-1-2*room <= length w." in text
    assert "2*length (root::a++b)-1 <= length w." in text
    assert "Admitted" not in text and "Axiom" not in text
    assert load().TOO_HIGH[0] in text
