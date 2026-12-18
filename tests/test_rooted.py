"""Which results about the game machines rest on the base, and which do not."""
import copy

import pytest

from research.frame import check_rooted as check

pytestmark = pytest.mark.per_test_timeout(3600)


def found(data):
    return {**data["base"], **data["own"]}


def test_the_record_is_consistent():
    data = check.record()
    check.judge(data, found(data))
    assert check.main(["--record"]) == 0


def test_every_game_has_results_on_both_sides():
    data = check.record()
    for game in ("Strip", "Tree", "Mix"):
        assert any(game in name for name in data["base"])
        assert any(game in name for name in data["own"])


def test_no_size_reaches_the_base():
    data = check.record()
    core = set(data["definition"]) | set(data["root"])
    for name, reached in data["own"].items():
        assert not core & set(reached), name
        assert set(reached) <= set(data["counting"]), name


def test_membership_reaches_the_whole_definition():
    data = check.record()
    for name in ("RootStrip.strip_member", "RootTree.tree_member", "RootMix.mix_member"):
        assert set(data["definition"]) <= set(data["base"][name])


def move(data, name, source, target):
    data[target][name] = data[source].pop(name)


def size_called_base(data):
    move(data, "RootStrip.reach_ceiling", "own", "base")


def merge_called_size(data):
    move(data, "RootMix.keep_merges_by_the_root", "base", "own")


def size_given_the_root(data):
    data["own"]["RootTree.tree_reach_floor"].append("Root.raise_merges")


def size_without_its_counting(data):
    data["own"]["RootMix.mix_ceiling"] = []


def result_dropped(data):
    del data["own"]["RootStrip.strip_ceiling"]


def result_on_both_sides(data):
    data["base"]["RootStrip.reach_ceiling"] = data["own"]["RootStrip.reach_ceiling"]


CHANGES = (size_called_base, merge_called_size, size_given_the_root,
           size_without_its_counting, result_dropped, result_on_both_sides)


@pytest.mark.parametrize("change", CHANGES, ids=lambda change: change.__name__)
def test_a_changed_record_fails(change):
    data = check.record()
    seen = found(data)
    changed = copy.deepcopy(data)
    change(changed)
    with pytest.raises(ValueError):
        check.judge(changed, seen if change is not size_given_the_root else found(changed))


def test_a_changed_report_fails():
    data = check.record()
    seen = copy.deepcopy(found(data))
    seen["RootStrip.reach_ceiling"] = ["AxThiele.ax_thiele", "ch22_toll.reach_wall"]
    with pytest.raises(ValueError):
        check.judge(data, seen)


def test_listing_reader():
    data = check.record()
    listing = "Root.raise_merges : forall x, x\nch22_toll.reach_wall.inner : nat\nOther.thing : nat\n"
    assert check.marks(data, listing) == ["Root.raise_merges", "ch22_toll.reach_wall"]


def test_the_note_puts_each_result_on_its_recorded_side():
    data = check.record()
    note = (check.HERE / "base_and_models.md").read_text(encoding="utf-8")
    base, rest = note.split("## What reaches the base")[1].split("## Sizes")
    sizes = rest.split("## Models that are not built as machines")[0]
    for name in data["base"]:
        short = "`" + name.split(".")[1] + "`"
        assert short in base and short not in sizes, name
    for name in data["own"]:
        short = "`" + name.split(".")[1] + "`"
        assert short in sizes and short not in base, name


def test_replay():
    assert check.main([]) == 0
