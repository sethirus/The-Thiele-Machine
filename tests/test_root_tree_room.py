"""The tree game's room thresholds as statements about the machine: an
independent count on small trees, the replay, and weakened sources that
must fail."""
from pathlib import Path
from tempfile import TemporaryDirectory

import pytest

from research.frame import check_root_tree_room
from tests.test_root_graph import cover, prices, tree_preds

SOURCE = (check_root_tree_room.HERE / "RootTreeRoom.v").read_text()
pytestmark = pytest.mark.per_test_timeout(3600)


def stock(h):
    return h + 2 if h <= 4 else h + 3


@pytest.mark.parametrize("h", [1, 2, 3])
def test_small_trees_meet_both_thresholds(h):
    nodes = range(1, 2 ** (h + 1))
    any_price, free = [], []
    for sp in range(1, h + 4):
        best = prices(tree_preds(h), sp, 1, nodes)
        reach = cover(best, 1)
        any_price.append(reach is not None)
        free.append(reach == 0)
    assert any_price.index(True) + 1 == h + 2
    assert free.index(True) + 1 == stock(h)
    assert all(any_price[h + 1:]) and all(free[stock(h) - 1:])


def test_the_replay_passes(capsys):
    with TemporaryDirectory(prefix="root-tree-room-") as directory:
        check_root_tree_room.check(Path(directory))
    assert check_root_tree_room.KEY % 3 in capsys.readouterr().out


CHANGES = {
    "a smaller room floor": ("-> In 1 D -> h + 2 <= s.", "-> In 1 D -> h + 3 <= s."),
    "attained with less room": ("ax_run (X:=tree_room h (h + 2)) tr", "ax_run (X:=tree_room h (h + 1)) tr"),
    "a free run with one mark": ("ax_total (X:=tree_room h s) tr = 0) <-> stock h <= s.",
                                 "ax_total (X:=tree_room h s) tr <= 1) <-> stock h <= s."),
    "the free threshold one lower": ("<-> stock h <= s.", "<-> stock h <= S s."),
}


def test_weakened_sources_fail():
    with TemporaryDirectory(prefix="root-tree-room-") as directory:
        tmp = Path(directory)
        coqc = check_root_tree_room.prepare(tmp)
        for name, (old, new) in CHANGES.items():
            assert SOURCE.count(old) == 1, name
            with pytest.raises(RuntimeError):
                check_root_tree_room.replay(tmp, coqc, SOURCE.replace(old, new))
