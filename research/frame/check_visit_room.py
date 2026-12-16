"""T21. Replay both inequalities on the actual graph game and exhaust the small boards."""
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
SOURCES = ("coq/kernel/nfi/UniversalCertificationCost.v", "monograph/checks/ch22_toll.v",
           "research/frame/VisitRoom.v")
SEARCH = "research/uncomputation/tree_clock.cpp"
# (height, stock) -> (first visit, number of canonical boards examined)
CASES = {(1, 3): (3, 6), (2, 4): (10, 20), (3, 5): (29, 197), (4, 6): (84, 4185),
         (5, 7): (-1, 147804), (5, 8): (190, 826432),
         (6, 8): (-1, 7749387), (6, 9): (531, 51366736)}


def validate(h, s, line):
    ticks, count = CASES[h, s]
    fields = line.split()
    if (fields[:6] != ["height", str(h), "slots", str(s), "reach", str(ticks)]
            or fields[8:10] != ["boards", str(count)]
            or (ticks < 0 and fields[6:8] != ["clean", "-1"])):
        raise ValueError(f"Changed visit result at height {h} with {s} slots")
    if (ticks >= 0) != (s >= h + 2 + (h >= 5)):
        raise ValueError("Disagreement with exact_visit")


def replay():
    with tempfile.TemporaryDirectory(prefix="visits-") as tmp:
        room = Path(tmp)
        for source in SOURCES:
            path = room / Path(source).name
            path.write_bytes((ROOT / source).read_bytes())
            report = subprocess.check_output(["coqc", "-q", path.name], cwd=room, text=True)
        if report.splitlines() != ["Closed under the global context"] * 3:
            raise ValueError("Unexpected visit dependencies")
        subprocess.run(["coqchk", "-silent", "VisitRoom"], check=True, cwd=room)
        exe = room / "tree"
        subprocess.run(["g++", "-std=c++17", "-O3", str(ROOT / SEARCH), "-o", exe], check=True)
        for h, s in CASES:
            validate(h, s, subprocess.check_output([exe, str(h), str(s)], cwd=room, text=True))
    print("L-T21")


if __name__ == "__main__":
    replay()
