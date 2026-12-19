"""Rerun the bead simulation printed in Chapter 20 and compare every figure.

The book prints a table of six tilt times, the sampling errors of its last
row, the prose reading of that row, and two fitted constants, one for each
time step. This script runs scripts/bead_erasure_sim.py at both time steps
with its default seeds and 3,000 paths, then checks each printed number
against the fresh run. It also checks the arithmetic of the prose and the
comparisons with the three experiments.
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
BOOK = ROOT / "monograph/monograph.tex"
SIM = ROOT / "scripts/bead_erasure_sim.py"
STEPS = (5e-4, 2.5e-4)

# The sentences the comparison relies on, as printed.
PROSE = (
    r"At 80 seconds the sampling errors are about $0.023\,kT$ for heat and $0.011\,kT$ for work.",
    "The tilt took 80 seconds, so the whole procedure took 82. Of 3,000 trials about 87 percent finished on the right.",
    r"Among the successes the controls put in $0.719\,kT$ on average and the bath received $0.693\,kT$.",
    r"With half-millisecond time steps the fitted constant was $(0.674\pm0.015)kT$.",
    r"At a quarter of a millisecond it was $(0.732\pm0.016)kT$.",
    r"The change of $0.058\,kT$ is almost four times the first fit's quoted sampling error.",
    r"For the top row their estimate of the average work in the slow limit was $(0.71\pm0.03)kT$, close to $0.693\,kT$.",
    r"For the bottom it was $(0.05\pm0.03)kT$. Two quoted error bars around that second estimate include zero.",
    r"their slow-limit average work was $(0.25\pm0.07)kT$, below $kT\ln 2$.",
    r"At that temperature the one-bit value is about $0.78\times0.693=0.54$ in room-temperature units of $kT$, close to the measured work.",
)


def printed_table(text):
    """The six rows of the simulated table: tilt time, success, heat, work."""
    head = "Tilt time (s) & Success rate & Heat out on success & Work in on success\\\\"
    start = text.index(head)
    body = text[start:text.index("\\bottomrule", start)]
    rows = re.findall(r"^(\d+)\s*&\s*([\d.]+)\s*&\s*([\d.]+)\s*&\s*([\d.]+)\\\\$", body, re.M)
    if len(rows) != 6:
        raise ValueError(f"expected six table rows, found {len(rows)}")
    return [(int(t), float(s), float(h), float(w)) for t, s, h, w in rows]


def prose(text):
    flat = " ".join(text.split())
    for sentence in PROSE:
        if " ".join(sentence.split()) not in flat:
            raise ValueError(f"book lacks: {sentence}")


def arithmetic():
    """The comparisons the prose makes, recomputed from the printed figures."""
    ln2 = math.log(2)
    assert round(ln2, 3) == 0.693
    assert abs(0.71 - ln2) <= 0.03            # "close to 0.693 kT": within one quoted error
    assert 0.05 - 2 * 0.03 < 0 < 0.05 + 2 * 0.03   # two error bars include zero
    assert 0.25 + 0.07 < ln2                  # below kT ln 2 even at one error
    assert round(0.78 * 0.693, 2) == 0.54 and abs(0.53 - 0.54) < 0.02
    assert round(0.732 - 0.674, 3) == 0.058
    assert 3.5 < 0.058 / 0.015 < 4            # "almost four times"
    assert round(0.719 - 0.693, 3) == 0.026   # the part that stayed in the bead
    assert 80 + 2 * 1 == 82                   # two one-second barrier ramps
    assert round(0.869 * 100) == 87


def run(step, folder):
    out = Path(folder) / f"bead_{step}.json"
    subprocess.run([sys.executable, str(SIM), "--dt", str(step), "--output", str(out)],
                   cwd=ROOT, check=True, stdout=subprocess.DEVNULL)
    report = json.loads(out.read_text())
    if report["status"] != "completed":
        raise RuntimeError(f"simulation at {step} did not complete")
    return report


def compare(table, coarse, fine):
    for (tau, success, heat, work), row in zip(table, coarse["rows"]):
        fresh = (row["tau"], round(row["success"]["mean"], 3),
                 round(row["heat_success"]["mean"], 3), round(row["work_success"]["mean"], 3))
        if fresh != (tau, success, heat, work):
            raise ValueError(f"table row {tau}: printed {(tau, success, heat, work)}, rerun {fresh}")
    last = coarse["rows"][-1]
    if (round(last["heat_success"]["standard_error"], 3), round(last["work_success"]["standard_error"], 3)) != (0.023, 0.011):
        raise ValueError("last-row sampling errors differ from the printed 0.023 and 0.011")
    if last["trajectories"] != 3000:
        raise ValueError("the printed run uses 3,000 paths")
    for report, printed in ((coarse, (0.674, 0.015)), (fine, (0.732, 0.016))):
        fit = report["fits"]["heat_success"]
        fresh = (round(fit["intercept"], 3), round(fit["sampling_standard_errors"][0], 3))
        if fresh != printed:
            raise ValueError(f"fitted constant at dt={report['rows'][0]['dt']}: printed {printed}, rerun {fresh}")


def main():
    text = BOOK.read_text()
    table = printed_table(text)
    prose(text)
    arithmetic()
    with TemporaryDirectory(prefix="heat-") as folder:
        coarse, fine = (run(step, folder) for step in STEPS)
    compare(table, coarse, fine)
    print("Bead table, errors, fits and experiment comparisons agree with a fresh run.")
    print("HEAT")


if __name__ == "__main__":
    main()
