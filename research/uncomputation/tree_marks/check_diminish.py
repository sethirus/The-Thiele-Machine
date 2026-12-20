"""Replay Diminish.v: the first mark comparison at every height.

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
           (HERE / "Diminish.v", 4)]
TOO_HIGH = ("4*length (root::a++b)-1-2*room <= length w.",
            "4*length (root::a++b)-2*room <= length w.")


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


if __name__ == "__main__":
    proofs()
    print("Diminish.v closed under the global context; coqchk passed; "
          "a floor one move too high is rejected.")
    print(f"Measured rows consistent with the proved statements: {data()}")
