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


def test_split_visit_rows_agree():
    text = (HERE / "ReachSplit.v").read_text()
    module = load()
    assert module.SPLIT_LOW[0] in text and module.SPLIT_ROOM[0] in text
    assert "Theorem split_savings_vanish s mm t0 t1 t2 : 2*m - 1 <= s -> m - 1 + T <= s -> s <= N ->" in text
    assert "Theorem even_height t s mm t0 t1 t2 : S h = 2*t -> 3*2^t - 2 <= s -> s <= N ->" in text
    assert "Hypothesis H1 : 1 <= h." in text
    assert "Admitted" not in text and "Axiom" not in text
    assert [module.split_room(h) for h in range(2, 8)] == [4, 7, 10, 15, 22, 31]
    assert module.split_rows() == 32


def test_threshold_visit_rows_agree():
    text = (HERE / "VisitBridge.v").read_text()
    module = load()
    assert module.STOCK_LOW[0] in text
    assert "Theorem savings_from_thresholds h s mm t0 t1 t2 : 1 <= h <= 6 ->" in text
    assert "Theorem misses_below_thresholds h s w D : 1 <= h <= 6 -> 1 <= s -> s < stock h ->" in text
    assert "Theorem visit_savings_vanish s s' mm t0 t1 t2 : Assign.visits h s -> s <= s' -> s' <= N ->" in text
    assert "Admitted" not in text and "Axiom" not in text
    assert module.STOCKS == {2: 4, 3: 6, 4: 8, 5: 13, 6: 18, 7: 26}
    assert module.threshold_rows() == (35, 9)


def test_small_room_comparison_rows_agree():
    text = (HERE / "SmallRoom.v").read_text()
    module = load()
    assert module.TWO_HIGH[0] in text and module.BEST_LOW[0] in text
    assert "Theorem first_comparison s t0 t1 t2 : targets (S h) s -> 2 <= s ->" in text
    assert "Theorem first_comparison_small h s t0 t1 t2 : 2 <= h ->" in text
    assert " 2*best h + 1 <= s -> best (S h) + 2 <= s -> s <= 2^(S h) ->" in text
    assert "Theorem clean_of_reaches h f1 f2 R1 B1 R2 B2 :" in text
    assert "Admitted" not in text and "Axiom" not in text
    assert [module.best(h) for h in range(2, 13)] == [4, 6, 8, 13, 18, 26, 46, 63, 94, 127, 190]
    assert module.small_ranges() == [(5, 13, 16), (6, 17, 32), (7, 27, 64), (8, 37, 128),
                                     (9, 53, 256), (10, 93, 512), (11, 127, 1024), (12, 189, 2048)]
    assert module.two_mark_rows() == (42, 39)


def test_spine_comparison_rows_agree():
    text = (HERE / "Spine.v").read_text()
    module = load()
    assert module.GROUP_HIGH[0] in text and module.SPINE_LOW[0] in text
    assert "Theorem comparison_at h s m t0 t1 t2 : 1 <= s -> kfloor (S h) s (S m) ->" in text
    assert "Theorem marks_floor h m w k : 1 <= s -> k <= m ->" in text
    assert "Lemma spine_step h s m : 0 < h -> 3 <= s -> s - 2 <= 2^(S h) - 1 ->" in text
    assert "Theorem comparison_small b j s t0 t1 t2 : 2 <= b ->" in text
    assert "Admitted" not in text and "Axiom" not in text
    ranges = module.spine_ranges()
    assert (5, 2, 10, 15) in ranges and (7, 3, 20, 31) in ranges and (12, 5, 129, 255) in ranges
    assert [r for r in ranges if r[1] == 1] == [(h, 1, lo, hi) for h, lo, hi in module.small_ranges()]
    assert module.spine_rows() == (211, 2)


def test_measured_one_mark_times_meet_the_group_floor_below_the_ranges():
    module = load()
    rows = {(h, s): clean for h, s, clean in module.frontiers()}
    for s in (10, 11):
        assert rows[(5, s)][1] == module.group_floor(5, s, 1)
        assert not any(h == 5 and k == 1 and lo <= s <= hi for h, k, lo, hi in module.spine_ranges())
    assert rows[(5, 9)][1] > module.group_floor(5, 9, 1)


def test_clean_threshold_base_rows_agree():
    text = (HERE / "CleanBridge.v").read_text()
    module = load()
    assert module.CLEAN_LOW[0] in text and module.BRIDGE_LOW[0] in text
    assert "Theorem clean_at h s : 1 <= h <= 6 -> VisitBridge.clean_stock h <= s -> s <= 4*2^h - 1 ->" in text
    assert "Theorem comparison_low B m s t0 t1 t2 : 2 <= B ->" in text
    assert "Admitted" not in text and "Axiom" not in text
    bridge = {(h, k): (lo, hi) for h, k, lo, hi in module.bridge_ranges()}
    for h, k, lo, hi in module.spine_ranges():
        assert bridge[(h, k)][0] <= lo and hi <= bridge[(h, k)][1]
    assert [r for r in module.bridge_ranges() if r[1] == 1][:5] == [
        (4, 1, 8, 8), (5, 1, 10, 16), (6, 1, 15, 32), (7, 1, 20, 64), (8, 1, 28, 128)]
    spine = {(h, k): (lo, hi) for h, k, lo, hi in module.spine_ranges()}
    for (h, k), pair in bridge.items():
        if k >= 2 or h >= 9:
            assert spine[(h, k)] == pair
    assert module.bridge_rows() == 5
