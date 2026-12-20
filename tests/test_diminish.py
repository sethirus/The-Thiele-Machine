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


def test_big_room_needs_no_premise():
    text = (HERE / "BigRoom.v").read_text()
    assert "Theorem targets_big s : 2^(S h)+1<=s -> targets h s." in text
    assert "Theorem savings_vanish_big s m t0 t1 t2 : 0<h -> a+1<=s ->" in text
    assert "Admitted" not in text and "Axiom" not in text
    assert load().SMALL_ROOM[0] in text


def test_targets_from_half_room():
    text = (HERE / "LeafDrop.v").read_text()
    assert load().HALF_ROOM[0] in text
    assert "Theorem first_comparison s t0 t1 t2 : 0<h -> 4<=s -> 2*a+1<=3*s ->" in text
    assert "Theorem one_mark_time s : 0<h -> 2^h+1<=s -> 4<=s -> optimal (S h) s." in text
    assert "Admitted" not in text and "Axiom" not in text


def test_one_mark_rows_agree():
    assert load().one_mark_rows() == 35


def test_reach_rows_agree():
    text = (HERE / "ReachRoom.v").read_text()
    assert load().REACH_HIGH[0] in text
    assert "Theorem reach_savings_vanish s m t0 t1 t2 : 1<=h -> a<=s ->" in text
    assert "Admitted" not in text and "Axiom" not in text
    assert load().reach_rows() == 25


def test_half_room_rows_agree():
    text = (HERE / "HalfRoom.v").read_text()
    assert load().HALF_EXCESS[0] in text
    assert "Theorem half_exact m t : 1<=m -> least (S (S g)) s m t ->" in text
    assert "Theorem half_savings_shrink m t0 t1 t2 :" in text
    assert "Hypothesis Lo:2^(S (S g))+1<=s." in text
    assert "Hypothesis Hi:s<=2*2^(S (S g))." in text
    assert "Admitted" not in text and "Axiom" not in text
    assert "Theorem height3_exact s m t : 5<=s<=8 -> 1<=m -> least 2 s m t ->" in text
    assert load().half_rows() == 12
