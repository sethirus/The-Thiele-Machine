"""Which laws reach the machine's definition and the root theorem: the
record, changes that must fail, and the two replays."""
import copy
import shutil

import pytest

from research.frame import check_rooted as check

DATA = check.record()
pytestmark = pytest.mark.per_test_timeout(7200)


def test_the_record_is_consistent_with_the_headline_lists():
    assert check.main(["--record"]) == 0
    assert list(DATA["results"]["coq"]) == list(check.COQ_HEADS)
    assert list(DATA["results"]["lean"]) == check.lean_heads()


def test_every_model_has_a_law_and_every_law_is_asked_about():
    assert DATA["laws"]["coq"] == ["RootLaws.strip_law", "RootLaws.tree_law", "RootLaws.mix_law"]
    assert DATA["laws"]["lean"] == ["AlarmMachine.law", "SealedMachine.law", "RefillMachine.law"]
    source = (check.HERE / "RootLaws.v").read_text()
    for law in DATA["laws"]["coq"]:
        assert f"Print Assumptions {law.split('.')[1]}." in source


def test_each_law_reaches_membership_and_the_root():
    for side in ("coq", "lean"):
        for law in DATA["laws"][side]:
            reached = DATA["results"][side][law]
            assert all(mark in reached for mark in DATA["definition"][side])
            assert any(mark in reached for mark in DATA["root"][side])


def test_the_walls_and_ceilings_alone_reach_neither():
    """The size of each bound is the model's own counting, and the record says so."""
    own = {
        "coq": ["RootStrip.reach_ceiling", "RootStrip.strip_ceiling", "RootTree.tree_reach_floor",
                "RootTree.tree_settle_floor", "RootMix.mix_ceiling", "RootMix.keep_ceiling"],
        "lean": ["AlarmMachine.clock", "SealedMachine.linear", "SealedMachine.ceiling",
                 "RefillMachine.paid", "RefillMachine.deliveries_needed"],
    }
    for side, names in own.items():
        for name in names:
            reached = DATA["results"][side][name]
            assert reached, name
            assert not any(mark in reached for mark in DATA["definition"][side] + DATA["root"][side])


def test_the_planted_theorems_are_rejected():
    for side in ("coq", "lean"):
        planted = DATA["planted"][side]
        with pytest.raises(ValueError):
            check.accept(DATA, side, planted, DATA["results"][side][planted])


def asked(side):
    return list(check.COQ_HEADS) if side == "coq" else check.lean_heads()


CHANGES = ["planted as a law", "a law off the root", "a law off the definition", "a part gained",
           "a part lost", "a head missing", "a head added", "planted accepted"]


@pytest.mark.parametrize("side", ["coq", "lean"])
@pytest.mark.parametrize("change", CHANGES)
def test_changes_fail(side, change):
    data = copy.deepcopy(DATA)
    found = copy.deepcopy(data["results"][side])
    names = asked(side)
    law, planted = data["laws"][side][0], data["planted"][side]
    if change == "planted as a law":
        data["laws"][side].append(planted)
    elif change == "a law off the root":
        kept = [mark for mark in found[law] if mark not in data["root"][side]]
        found[law] = data["results"][side][law] = kept
    elif change == "a law off the definition":
        kept = [mark for mark in found[law] if mark not in data["definition"][side]]
        found[law] = data["results"][side][law] = kept
    elif change == "a part gained":
        found[names[4]] = found[names[4]] + ["something else"]
    elif change == "a part lost":
        found[law] = found[law][:-1]
    elif change == "a head missing":
        del found[names[3]]
    elif change == "a head added":
        names = names + ["Another.law"]
    else:
        found[planted] = data["results"][side][planted] = list(data["results"][side][law])
    with pytest.raises(ValueError):
        check.compare(data, side, found, names)


def test_the_listing_reader_takes_names_at_the_start_of_a_line():
    listing = "Transparent constants:\nRoot.keeps_apart : forall A,\n   Root.no_return : x\n" \
              "Opaque constants:\nRoot.raise_merges : forall (A : Type)\nch22_toll.LastPennyFloor.step : nat\n"
    assert check.marks(listing) == ["Root.raise_merges", "ch22_toll.LastPennyFloor"]


def test_replay_coq(tmp_path):
    check.compare(DATA, "coq", check.coq_report(tmp_path), check.COQ_HEADS)


@pytest.mark.skipif(shutil.which("lake") is None, reason="needs the Lean toolchain")
def test_replay_lean():
    check.compare(DATA, "lean", check.check_connected.parse(check.lean_report()), check.lean_heads())
