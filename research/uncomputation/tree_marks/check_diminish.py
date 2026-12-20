"""Replay Diminish.v, BigRoom.v, LeafDrop.v, ReachRoom.v and HalfRoom.v: mark savings on complete trees.

Compiles the marks proofs it rests on in an empty directory, checks each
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
           (HERE / "Zones.v", 2), (HERE / "HalfRoom.v", 2)]
TOO_HIGH = ("4*length (root::a++b)-1-2*room <= length w.",
            "4*length (root::a++b)-2*room <= length w.")
SMALL_ROOM = ("Theorem targets_big s : 2^(S h)+1<=s -> targets h s.",
              "Theorem targets_big s : 2^(S h)<=s -> targets h s.")
REACH_HIGH = (" 2*(2*a-1) - Nat.min s (2*a-1) <= length w.",
              " 2*(2*a-1) - Nat.min s (2*a-1) < length w.")
HALF_EXCESS = (" | 3 => w\n", " | 3 => w+1\n")
HALF_ROOM = ("Theorem targets_from h s : 0<h -> 2^h+1<=s -> 4<=s -> targets h s.",
             "Theorem targets_from h s : 0<h -> 2^h<=s -> 4<=s -> targets h s.")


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
        compile_all(work, SOURCES)
        subprocess.run(["coqchk", "-silent", "-bytecode-compiler", "yes",
                        *(s.stem for s, _ in SOURCES)], cwd=work, check=True)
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


def half_excess(q, s, m):
    sub = lambda x, y: max(x - y, 0)
    u, v, w = sub(2 * q - 1, s), sub(2 * q + 1, s), sub(q + 3, s)
    return [4 * q - 1 - s, u + v, min(v, u + w), w][m] if m < 4 else 0


def half_rows():
    """Measured clean rows against HalfRoom.half_exact and half_lower: on the
    tree with 2^h leaves, h >= 4, q = 2^(h-1), every room q+1 <= s <= 2q has
    clean time 2N - 1 + 2 z(m) for every listed budget m >= 1, and at least
    that with no marks."""
    checked = 0
    for h, s, clean in frontiers():
        q, n = 2 ** (h - 1), 2 ** (h + 1) - 1
        if h < 4 or not q + 1 <= s <= 2 * q:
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


if __name__ == "__main__":
    proofs()
    print("Diminish.v, BigRoom.v, LeafDrop.v, ReachRoom.v, Zones.v and HalfRoom.v closed "
          "under the global context; coqchk passed; a floor one move too high, a full "
          "room one site smaller, a room of 2^h, a visit floor one move too high and a "
          "three-mark excess one too high are rejected.")
    print(f"Measured rows consistent with the proved statements: {data()}")
    print(f"Measured one-mark times equal to the proved price: {one_mark_rows()}")
    print(f"Measured first visits equal to the proved floor: {reach_rows()}")
    print(f"Measured half-room rows equal to the proved times: {half_rows()}")
