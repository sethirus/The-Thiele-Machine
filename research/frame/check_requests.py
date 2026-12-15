"""Reproduce all 800,000 instructions and check the unrounded Chapter 16 bill."""
from pathlib import Path
import random
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
SOURCES = ("coq/kernel/nfi/UniversalCertificationCost.v",
           "monograph/checks/ch16_twenty_thousand_programs.v", "research/frame/Requests.v")
EXAMPLE = "monograph/checks/ch16_reading_the_box.py"
EXPECTED = (519851, (179490, 69339, 118314, 160061), (37564, 0, 0, 0), 3)


def count():
    # A single list of checked editions suffices for the first three columns.
    dealer = random.Random(2)
    asks = most = 0
    quick, errors = [0] * 4, [0] * 4
    for _ in range(20000):
        value = edition = 0
        marks, values = set(), set()
        for _ in range(40):
            draw = dealer.random()
            if draw < .2:
                value = dealer.randrange(6)
                edition += 1
            elif draw < .35:
                if value % 2 == 0:
                    marks.add(edition)
                    values.add(value)
            else:
                asks += 1
                for j, tick in enumerate((any((m - edition) % 4 == 0 for m in marks),
                                          edition < 4 and edition in marks,
                                          edition in marks, value in values)):
                    quick[j] += tick
                    errors[j] += tick * (value % 2)
        most = max(most, len(values))
    return asks, tuple(quick), tuple(errors), most


def verify(totals, reports, example):
    if totals != EXPECTED:
        raise ValueError("Different request totals before rounding")
    if reports != [["Closed under the global context"] * n for n in (1, 12, 2)]:
        raise ValueError("Incomplete or open program proofs")
    asks, quick, errors, most = totals
    expected = [f"plain long way, average steps: {asks * 1000 // 20000}"]
    for j, q in enumerate(quick):
        bill = (1000 * asks - 999 * q) // 20000
        expected.append(f"door {j+1} wrong answers: {errors[j]} average steps: {bill}")
    expected += ["door 2 with editions that never run out, wrong answers: 0",
                 f"door 4, most boxes any program used: {most}"]
    lines = example.splitlines()
    if lines[:7] != expected or lines[-1:] != ["failures: 0 []"]:
        raise ValueError("Different answers in the four individual machines")
    return "L-55b"


def replay():
    with tempfile.TemporaryDirectory(prefix="requests-") as tmp:
        room = Path(tmp)
        results = []
        for path in SOURCES:
            local = room / Path(path).name
            local.write_bytes((ROOT / path).read_bytes())
            results.append(subprocess.check_output(
                ["coqc", "-q", local.name], cwd=room, text=True).splitlines())
        subprocess.run(["coqchk", "-silent", "-bytecode-compiler", "yes", *[Path(s).stem for s in SOURCES]],
                       check=True, cwd=room)
        examples = subprocess.check_output([sys.executable, str(ROOT / EXAMPLE)], cwd=room, text=True)
        return verify(count(), results, examples)


if __name__ == "__main__":
    print(replay())
