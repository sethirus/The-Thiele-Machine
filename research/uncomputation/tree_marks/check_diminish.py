"""Replay Diminish.v, BigRoom.v, LeafDrop.v, ReachRoom.v, HalfRoom.v, ReachSplit.v, VisitBridge.v, SmallRoom.v, Spine.v and CleanBridge.v: mark savings on complete trees.

Compiles the marks proofs it rests on in an empty directory, with the
clock tools' visit thresholds that VisitBridge.v uses, checks each
module's assumption reports, reruns coqchk, and confirms that a floor one
move too high is rejected. Then compares the proved statements with the
measured clean frontiers in frontiers.txt.
"""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SOURCES = [(ROOT / "coq/kernel/nfi/UniversalCertificationCost.v", 1),
           (ROOT / "monograph/checks/ch22_toll.v", None),
           (HERE / "Frontier.v", 5), (HERE / "Gap.v", 3), (HERE / "Splice.v", 3),
           (HERE / "Diminish.v", 4), (HERE / "BigRoom.v", 4),
           (HERE / "LeafDrop.v", 3), (HERE / "ReachRoom.v", 3),
           (HERE / "Zones.v", 2), (HERE / "HalfRoom.v", 4),
           (HERE / "ReachSplit.v", 4)]
CLOCKS = HERE.parent / "tree_clock_tools/checked"
# The visit thresholds of the clock tools, in the order check_corners.py builds them.
THRESHOLD_SOURCES = [(ROOT / "monograph/checks/ch22_tree_floors.v", 8)] + [
    (CLOCKS / (name + ".v"), count) for name, count in (
        ("TreeView", 2), ("Fold", 2), ("Crossing", 1), ("Recover", 1), ("Early", 2),
        ("Fill", 4), ("CleanFill", 2), ("Weave", 3), ("Hills", 1), ("Match", 4),
        ("Finish", 5), ("Prune", 4), ("Corners", 4), ("Packed", 2), ("Plan", 4),
        ("Totals", 7), ("Assign", 5), ("Pending", 7), ("Extract", 1), ("Converse", 4),
        ("Least", 1))] + [(HERE / "VisitBridge.v", 3), (HERE / "SmallRoom.v", 3), (HERE / "Spine.v", 3),
                                (HERE / "CleanBridge.v", 3)]
TOO_HIGH = ("4*length (root::a++b)-1-2*room <= length w.",
            "4*length (root::a++b)-2*room <= length w.")
SMALL_ROOM = ("Theorem targets_big s : 2^(S h)+1<=s -> targets h s.",
              "Theorem targets_big s : 2^(S h)<=s -> targets h s.")
REACH_HIGH = (" 2*(2*a-1) - Nat.min s (2*a-1) <= length w.",
              " 2*(2*a-1) - Nat.min s (2*a-1) < length w.")
HALF_EXCESS = (" | 3 => w\n", " | 3 => w+1\n")
HALF_ROOM = ("Theorem targets_from h s : 0<h -> 2^h+1<=s -> 4<=s -> targets h s.",
             "Theorem targets_from h s : 0<h -> 2^h<=s -> 4<=s -> targets h s.")
SPLIT_LOW = (" exists w B, gplay tree s [] w 0 B /\\ In 1 B /\\ length w = 2*N - s.",
             " exists w B, gplay tree s [] w 0 B /\\ In 1 B /\\ length w = 2*N - s - 1.")
STOCK_LOW = ("Definition stock h := match h with 1 => 4 | 2 => 6 | 3 => 8 | 4 => 13 | 5 => 18 | _ => 26 end.",
             "Definition stock h := match h with 1 => 4 | 2 => 6 | 3 => 8 | 4 => 13 | 5 => 17 | _ => 26 end.")
STOCKS = {2: 4, 3: 6, 4: 8, 5: 13, 6: 18, 7: 26}
TWO_HIGH = ("Lemma two_bound h : 1 <= s -> bound s h 2 (2^(S h) + 1 - 3*s).",
            "Lemma two_bound h : 1 <= s -> bound s h 2 (2^(S h) + 2 - 3*s).")
BEST_LOW = (" | 2 => 4 | 3 => 6 | 4 => 8 | 5 => 13 | 6 => 18 | 7 => 26\n",
            " | 2 => 4 | 3 => 6 | 4 => 8 | 5 => 12 | 6 => 18 | 7 => 26\n")
GROUP_HIGH = ("Lemma marks_bound h m : 1 <= s -> bound s h m (2^(S h) - 1 + m - S m * s).",
              "Lemma marks_bound h m : 1 <= s -> bound s h m (2^(S h) + m - S m * s).")
SPINE_LOW = (" 2*best b + 1 <= s -> best (S b + j) + 2 <= s -> s <= 2^(S (S b)) - 1 ->",
             " 2*best b + 1 <= s -> best (S b + j) + 1 <= s -> s <= 2^(S (S b)) - 1 ->")
CLEAN_LOW = (" | 2 => 5 | 3 => 7 | 4 => 9 | 5 => 13 | 6 => 19 | 7 => 27\n",
             " | 2 => 5 | 3 => 7 | 4 => 9 | 5 => 12 | 6 => 19 | 7 => 27\n")
BRIDGE_LOW = (" cfloor B <= s -> best (B + m) + 2 <= s -> s <= 2^(S B) - 1 ->",
              " cfloor B <= s -> best (B + m) + 1 <= s -> s <= 2^(S B) - 1 ->")
CLEAN_STOCKS = {2: 5, 3: 7, 4: 9, 5: 13, 6: 19, 7: 27}
SPLIT_ROOM = ("Theorem odd_height t s mm t0 t1 t2 : S h = 2*t+1 -> 2^(t+2) - 1 <= s -> s <= N ->",
              "Theorem odd_height t s mm t0 t1 t2 : S h = 2*t+1 -> 2^(t+2) - 2 <= s -> s <= N ->")


def compile_all(work, sources):
    for source, count in sources:
        (work / source.name).write_bytes(source.read_bytes())
        out = subprocess.run(["coqc", "-q", "-noglob", source.name], cwd=work, check=True,
                             text=True, stdout=subprocess.PIPE).stdout
        if count is not None and out.splitlines() != ["Closed under the global context"] * count:
            raise ValueError("Unexpected assumptions in " + source.name)


def proofs():
    with tempfile.TemporaryDirectory(prefix="diminish-") as tmp:
        work = Path(tmp)
        compile_all(work, SOURCES + THRESHOLD_SOURCES)
        subprocess.run(["coqchk", "-silent", "-bytecode-compiler", "yes",
                        *(s.stem for s, _ in SOURCES + THRESHOLD_SOURCES)], cwd=work, check=True)
        text = (HERE / "Diminish.v").read_text()
        if text.count(TOO_HIGH[0]) != 1:
            raise ValueError("Mutation target missing")
        (work / "Diminish.v").write_text(text.replace(*TOO_HIGH))
        bad = subprocess.run(["coqc", "-q", "-noglob", "Diminish.v"], cwd=work,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if bad.returncode == 0:
            raise ValueError("A floor one move too high was accepted")
        (work / "Diminish.v").write_text(text)
        subprocess.run(["coqc", "-q", "-noglob", "Diminish.v"], cwd=work, check=True,
                       stdout=subprocess.PIPE)
        big = (HERE / "BigRoom.v").read_text()
        if big.count(SMALL_ROOM[0]) != 1:
            raise ValueError("Mutation target missing in BigRoom.v")
        (work / "BigRoom.v").write_text(big.replace(*SMALL_ROOM))
        bad = subprocess.run(["coqc", "-q", "-noglob", "BigRoom.v"], cwd=work,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if bad.returncode == 0:
            raise ValueError("The targets were accepted in a room one site smaller")
        (work / "BigRoom.v").write_text(big)
        subprocess.run(["coqc", "-q", "-noglob", "BigRoom.v"], cwd=work, check=True,
                       stdout=subprocess.PIPE)
        drop = (HERE / "LeafDrop.v").read_text()
        if drop.count(HALF_ROOM[0]) != 1:
            raise ValueError("Mutation target missing in LeafDrop.v")
        (work / "LeafDrop.v").write_text(drop.replace(*HALF_ROOM))
        bad = subprocess.run(["coqc", "-q", "-noglob", "LeafDrop.v"], cwd=work,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if bad.returncode == 0:
            raise ValueError("The targets were accepted in a room of 2^h")
        (work / "LeafDrop.v").write_text(drop)
        subprocess.run(["coqc", "-q", "-noglob", "LeafDrop.v"], cwd=work, check=True,
                       stdout=subprocess.PIPE)
        reach = (HERE / "ReachRoom.v").read_text()
        if reach.count(REACH_HIGH[0]) != 1:
            raise ValueError("Mutation target missing in ReachRoom.v")
        (work / "ReachRoom.v").write_text(reach.replace(*REACH_HIGH))
        bad = subprocess.run(["coqc", "-q", "-noglob", "ReachRoom.v"], cwd=work,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if bad.returncode == 0:
            raise ValueError("A visit floor one move too high was accepted")
        (work / "ReachRoom.v").write_text(reach)
        subprocess.run(["coqc", "-q", "-noglob", "ReachRoom.v"], cwd=work, check=True,
                       stdout=subprocess.PIPE)
        half = (HERE / "HalfRoom.v").read_text()
        if half.count(HALF_EXCESS[0]) != 1:
            raise ValueError("Mutation target missing in HalfRoom.v")
        (work / "HalfRoom.v").write_text(half.replace(*HALF_EXCESS))
        bad = subprocess.run(["coqc", "-q", "-noglob", "HalfRoom.v"], cwd=work,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if bad.returncode == 0:
            raise ValueError("A three-mark excess one too high was accepted")
        (work / "HalfRoom.v").write_text(half)
        subprocess.run(["coqc", "-q", "-noglob", "HalfRoom.v"], cwd=work, check=True,
                       stdout=subprocess.PIPE)
        split = (HERE / "ReachSplit.v").read_text()
        for target, message in ((SPLIT_LOW, "A split visit one move below the floor was accepted"),
                                (SPLIT_ROOM, "The odd-height split was accepted one place lower")):
            if split.count(target[0]) != 1:
                raise ValueError("Mutation target missing in ReachSplit.v")
            (work / "ReachSplit.v").write_text(split.replace(*target))
            bad = subprocess.run(["coqc", "-q", "-noglob", "ReachSplit.v"], cwd=work,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if bad.returncode == 0:
                raise ValueError(message)
        bridge = (HERE / "VisitBridge.v").read_text()
        if bridge.count(STOCK_LOW[0]) != 1:
            raise ValueError("Mutation target missing in VisitBridge.v")
        (work / "VisitBridge.v").write_text(bridge.replace(*STOCK_LOW))
        bad = subprocess.run(["coqc", "-q", "-noglob", "VisitBridge.v"], cwd=work,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if bad.returncode == 0:
            raise ValueError("A height-six visit threshold one place lower was accepted")
        small = (HERE / "SmallRoom.v").read_text()
        for target, message in ((TWO_HIGH, "A two-mark floor one repeat too high was accepted"),
                                (BEST_LOW, "A height-five visit floor one place lower was accepted")):
            if small.count(target[0]) != 1:
                raise ValueError("Mutation target missing in SmallRoom.v")
            (work / "SmallRoom.v").write_text(small.replace(*target))
            bad = subprocess.run(["coqc", "-q", "-noglob", "SmallRoom.v"], cwd=work,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if bad.returncode == 0:
                raise ValueError(message)
        (work / "SmallRoom.v").write_text(small)
        subprocess.run(["coqc", "-q", "-noglob", "SmallRoom.v"], cwd=work, check=True,
                       stdout=subprocess.PIPE)
        spine = (HERE / "Spine.v").read_text()
        for target, message in ((GROUP_HIGH, "A group floor one repeat too high was accepted"),
                                (SPINE_LOW, "A spine one visit place lower was accepted")):
            if spine.count(target[0]) != 1:
                raise ValueError("Mutation target missing in Spine.v")
            (work / "Spine.v").write_text(spine.replace(*target))
            bad = subprocess.run(["coqc", "-q", "-noglob", "Spine.v"], cwd=work,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if bad.returncode == 0:
                raise ValueError(message)
        (work / "Spine.v").write_text(spine)
        subprocess.run(["coqc", "-q", "-noglob", "Spine.v"], cwd=work, check=True,
                       stdout=subprocess.PIPE)
        bridge = (HERE / "CleanBridge.v").read_text()
        for target, message in ((CLEAN_LOW, "A height-five clean threshold one place lower was accepted"),
                                (BRIDGE_LOW, "A lower base one visit place lower was accepted")):
            if bridge.count(target[0]) != 1:
                raise ValueError("Mutation target missing in CleanBridge.v")
            (work / "CleanBridge.v").write_text(bridge.replace(*target))
            bad = subprocess.run(["coqc", "-q", "-noglob", "CleanBridge.v"], cwd=work,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if bad.returncode == 0:
                raise ValueError(message)


def frontiers():
    """Rows of exact clean times by budget, filled forward where unlisted."""
    rows, h = [], None
    for line in (HERE / "frontiers.txt").read_text().splitlines():
        if line.startswith("## h="):
            h = int(line.split()[1][2:])
        elif line.startswith("S=") and "…" not in line and "stopped" not in line:
            s = int(line.split()[0][2:]) if line[2] != " " else int(line.split()[1])
            clean = line.split("clean[")[1].rstrip("]")
            pairs = [tuple(map(int, p.split(":"))) for p in clean.split(", ")]
            rows.append((h, s, dict(pairs)))
    return rows


def data():
    checked = 0
    for h, s, clean in frontiers():
        a, n = 2 ** h, 2 ** (h + 1) - 1
        if h < 2 or 3 * s < 2 * a + 1 or 1 not in clean:
            continue
        times, last = {}, None
        for m in range(max(clean) + 1):
            last = clean.get(m, last)
            times[m] = last
        if None in (times.get(0), times.get(1)):
            continue
        t0, t1, t2 = times[0], times[1], times.get(2, times[1])
        assert t0 >= 4 * n - 1 - 2 * s and t2 >= 2 * n - 1, (h, s)
        assert t1 - t2 <= t0 - t1, (h, s)
        if s >= a + 1:
            assert t1 == 2 * n - 1, (h, s)
        checked += 1
    return checked


def one_mark_rows():
    """Measured one-mark clean times against Splice.price wherever
    LeafDrop.one_mark_time applies: outer height H >= 2, s >= 2^(H-1) + 1
    and s >= 4."""
    sub = lambda x, y: max(x - y, 0)
    checked = 0
    for big_h, s, clean in frontiers():
        if big_h < 2 or 1 not in clean or s < 2 ** (big_h - 1) + 1 or s < 4:
            continue
        a = 2 ** big_h
        t1 = min(v for m, v in clean.items() if m <= 1)
        assert t1 == 2 * (2 * a - 1) - 1 + 2 * max(sub(2 * a, 2 * s), sub(a + 1, s)), (big_h, s)
        checked += 1
    return checked


def reach_rows():
    """Measured first-visit rows against ReachRoom.reach_exact: on the tree
    with 2^h leaves, h >= 2, every room of at least 2^h pennies visits the
    root in 2N - min(S, N) moves at every budget."""
    rows = []
    h = None
    for line in (HERE / "frontiers.txt").read_text().splitlines():
        if line.startswith("## h="):
            h = int(line.split()[1][2:])
        elif line.startswith("S=") and "reach[" in line:
            s = int(line[2:].split()[0])
            reach = line.split("reach[")[1].split("]")[0]
            rows.append((h, s, dict(tuple(map(int, p.split(":"))) for p in reach.split(", "))))
    checked = 0
    for h, s, reach in rows:
        n = 2 ** (h + 1) - 1
        if h < 2 or s < 2 ** h:
            continue
        assert set(reach.values()) == {2 * n - min(s, n)}, (h, s)
        checked += 1
    return checked


def split_room(h):
    """The least room ReachSplit.v covers on the tree with 2^h leaves, h >= 2:
    3 * 2^t - 2 when h = 2t and 2^(t+2) - 1 when h = 2t + 1."""
    t = h // 2
    return 3 * 2 ** t - 2 if h % 2 == 0 else 2 ** (t + 2) - 1


def split_rows():
    """Measured first-visit rows against ReachSplit.even_height and odd_height:
    on the tree with 2^h leaves, h >= 2, every room from split_room(h) to N
    visits the root in 2N - S moves at every budget, as split_exact gives."""
    checked = 0
    h = None
    for line in (HERE / "frontiers.txt").read_text().splitlines():
        if line.startswith("## h="):
            h = int(line.split()[1][2:])
        elif line.startswith("S=") and "reach[" in line:
            s = int(line[2:].split()[0])
            n = 2 ** (h + 1) - 1
            if h < 2 or not split_room(h) <= s <= n:
                continue
            reach = line.split("reach[")[1].split("]")[0]
            values = {int(p.split(":")[1]) for p in reach.split(", ")}
            assert values == {2 * n - s}, (h, s)
            checked += 1
    return checked


def threshold_rows():
    """Measured first-visit rows against VisitBridge.savings_from_thresholds and
    misses_below_thresholds: on the tree with 2^h leaves, 2 <= h <= 7, every
    room from the threshold to N visits the root in 2N - S moves at every
    budget, and every smaller room with a measured unmarked visit takes more."""
    met = missed = 0
    h = None
    for line in (HERE / "frontiers.txt").read_text().splitlines():
        if line.startswith("## h="):
            h = int(line.split()[1][2:])
        elif line.startswith("S=") and "reach[" in line and h in STOCKS:
            s = int(line[2:].split()[0])
            n = 2 ** (h + 1) - 1
            reach = line.split("reach[")[1].split("]")[0]
            times = dict(tuple(map(int, p.split(":"))) for p in reach.split(", "))
            if STOCKS[h] <= s <= n:
                assert set(times.values()) == {2 * n - s}, (h, s)
                met += 1
            elif 0 in times:
                assert times[0] > 2 * n - s, (h, s)
                missed += 1
    return met, missed


def half_excess(q, s, m):
    sub = lambda x, y: max(x - y, 0)
    u, v, w = sub(2 * q - 1, s), sub(2 * q + 1, s), sub(q + 3, s)
    return [4 * q - 1 - s, u + v, min(v, u + w), w][m] if m < 4 else 0


def half_rows():
    """Measured clean rows against HalfRoom.half_exact and half_lower: on the
    tree with 2^h leaves, h >= 3, q = 2^(h-1), every room q+1 <= s <= 2q has
    clean time 2N - 1 + 2 z(m) for every listed budget m >= 1, and at least
    that with no marks."""
    checked = 0
    for h, s, clean in frontiers():
        q, n = 2 ** (h - 1), 2 ** (h + 1) - 1
        if h < 3 or not q + 1 <= s <= 2 * q:
            continue
        last = None
        for m in range(max(clean) + 1):
            last = clean.get(m, last)
            if last is None:
                continue
            if m == 0:
                assert last >= 2 * n - 1 + 2 * half_excess(q, s, 0), (h, s)
            else:
                assert last == 2 * n - 1 + 2 * half_excess(q, s, m), (h, s, m)
        checked += 1
    return checked


def best(height):
    """SmallRoom.best: the least room of a proved first-visit floor at height >= 2."""
    if height in STOCKS:
        return STOCKS[height]
    t = height // 2
    return 3 * 2 ** t - 2 if height % 2 == 0 else 2 ** (t + 2) - 1


def small_ranges(top=12):
    """SmallRoom.first_comparison_small: on the tree with 2^H leaves, the
    second mark saves no more than the first in every room from
    max(2 best(H-2) + 1, best(H-1) + 2) up to half the leaves."""
    ranges = []
    for height in range(4, top + 1):
        low, high = max(2 * best(height - 2) + 1, best(height - 1) + 2), 2 ** (height - 1)
        if low <= high:
            ranges.append((height, low, high))
    return ranges


def two_mark_rows():
    """Measured clean rows against SmallRoom.two_marks_small and the first
    comparison: with at most two marks the clean time is at least
    2N - 1 + 2 (2a + 1 - 3S), and wherever t0, t1 and t2 are all measured,
    t1 - t2 <= t0 - t1."""
    floors = compared = 0
    for h, s, clean in frontiers():
        a, n = 2 ** h, 2 ** (h + 1) - 1
        times, last = {}, None
        for m in range(3):
            last = clean.get(m, last)
            times[m] = last
        if times[2] is not None:
            assert times[2] >= 2 * n - 1 + 2 * max(0, 2 * a + 1 - 3 * s), (h, s)
            floors += 1
        if None not in times.values():
            assert times[1] - times[2] <= times[0] - times[1], (h, s)
            compared += 1
    return floors, compared


def group_floor(h, s, m):
    """Spine.marks_floor: with at most m marks, 2N - 1 + 2 (N + m - (m+1) S)."""
    n = 2 ** (h + 1) - 1
    return 2 * n - 1 + 2 * max(0, n + m - (m + 1) * s)


def spine_ranges(top=12):
    """Spine.comparison_small: on the tree with 2^T leaves, the comparison
    with middle budget k holds in every room from
    max(2 best(T-k-1) + 1, best(T-1) + 2) up to 2^(T-k+1) - 1; listed up to
    half the leaves."""
    ranges = []
    for height in range(4, top + 1):
        for k in range(1, height - 2):
            b = height - k - 1
            low = max(2 * best(b) + 1, best(height - 1) + 2)
            high = min(2 ** (b + 2) - 1, 2 ** (height - 1))
            if low <= high:
                ranges.append((height, k, low, high))
    return ranges


def cfloor(height):
    """CleanBridge.cfloor: the least room of a proved unmarked clean floor."""
    return CLEAN_STOCKS.get(height, 2 * best(height - 1) + 1)


def bridge_ranges(top=12):
    """CleanBridge.comparison_low: on the tree with 2^T leaves, the
    comparison with middle budget k holds in every room from
    max(cfloor(T-k), best(T-1) + 2) up to 2^(T-k+1) - 1; listed up to half
    the leaves."""
    ranges = []
    for height in range(3, top + 1):
        for k in range(1, height - 1):
            b = height - k
            low = max(cfloor(b), best(height - 1) + 2)
            high = min(2 ** (b + 1) - 1, 2 ** (height - 1))
            if low <= high:
                ranges.append((height, k, low, high))
    return ranges


def bridge_rows():
    """Measured middle times in the ranges of comparison_low equal the group floor."""
    exact = 0
    ranges = bridge_ranges()
    for h, s, clean in frontiers():
        for height, k, low, high in ranges:
            if height == h and low <= s <= high and k in clean:
                assert clean[k] == group_floor(h, s, k), (h, s, k)
                exact += 1
    return exact


def spine_rows():
    """Measured clean rows against Spine.v: every measured time is at or
    above the group floor, and in the ranges of comparison_small the
    measured middle time equals it."""
    floors = exact = 0
    ranges = spine_ranges()
    for h, s, clean in frontiers():
        for m, t in clean.items():
            assert t >= group_floor(h, s, m), (h, s, m)
            floors += 1
        for height, k, low, high in ranges:
            if height == h and low <= s <= high and k in clean:
                assert clean[k] == group_floor(h, s, k), (h, s, k)
                exact += 1
    return floors, exact


if __name__ == "__main__":
    proofs()
    print("Diminish.v, BigRoom.v, LeafDrop.v, ReachRoom.v, Zones.v, HalfRoom.v, "
          "ReachSplit.v, VisitBridge.v, SmallRoom.v, Spine.v and CleanBridge.v closed under the "
          "global context; "
          "coqchk passed; "
          "a floor one move too high, a full room one site smaller, a room of 2^h, a visit floor "
          "one move too high, a three-mark excess one too high, a split visit one move below the "
          "floor, an odd-height split one place lower, a height-six visit threshold one place "
          "lower, a two-mark floor one repeat too high, a height-five visit floor one place "
          "lower, a group floor one repeat too high, a spine one visit place lower, a "
          "height-five clean threshold one place lower and a lower base one visit place lower "
          "are rejected.")
    print(f"Measured rows consistent with the proved statements: {data()}")
    print(f"Measured one-mark times equal to the proved price: {one_mark_rows()}")
    print(f"Measured first visits equal to the proved floor: {reach_rows()}")
    print(f"Measured half-room rows equal to the proved times: {half_rows()}")
    print(f"Measured first visits equal to the split floor: {split_rows()}")
    met, missed = threshold_rows()
    print(f"Measured first visits at or above the thresholds equal to the floor: {met}; "
          f"below them with no mark, above it: {missed}")
    floors, compared = two_mark_rows()
    print(f"Measured two-mark clean times at or above the proved floor: {floors}; "
          f"rows where the second mark saves no more than the first: {compared}")
    print("Rooms where the first comparison is now proved (height, from, to): "
          + ", ".join(f"{h}: {lo}-{hi}" for h, lo, hi in small_ranges()))
    floors, exact = spine_rows()
    print(f"Measured clean times at or above the group floor: {floors}; "
          f"middle times in the spine ranges equal to it: {exact}")
    print("Spine ranges (height, middle budget, from, to): "
          + ", ".join(f"{h}/{k}: {lo}-{hi}" for h, k, lo, hi in spine_ranges()))
    print(f"Measured middle times in the ranges from the clean thresholds equal to the group "
          f"floor: {bridge_rows()}")
    print("Ranges from the clean thresholds (height, middle budget, from, to): "
          + ", ".join(f"{h}/{k}: {lo}-{hi}" for h, k, lo, hi in bridge_ranges()))
