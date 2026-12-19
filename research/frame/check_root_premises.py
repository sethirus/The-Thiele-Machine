"""Replay RootPremises.v: for each part of the root, a machine that drops
the part's premise and loses its conclusion."""

import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from . import check_root

HERE = Path(__file__).resolve().parent
RESULTS = (
    "the_switch_returns",
    "the_counter_merges_nothing",
    "the_latch_stays_in_two_states",
)
STATED = (
    "  ~ ax_grows (X:=switch) /\\",
    "  ax_thiele counter (fun n => n = 0) /\\ forall i, ax_step_injective counter i.",
    "  ax_thiele latch (fun b => b = false) /\\\n  ~ ax_step_injective latch tt /\\",
    "    (forall n, n <= T -> In (turns latch w n x) row) /\\ ~ (T + 1 <= length row).",
)
BANNED = ("Axiom", "Admitted", "Parameter", "Conjecture", "Hypothesis")
KEY = "RootPremises: %d results closed under the global context; coqchk passed."


def source():
    return (HERE / "RootPremises.v").read_text(encoding="utf-8")


def stated(text):
    asked = tuple(line.split()[2].rstrip(".") for line in text.splitlines()
                  if line.startswith("Print Assumptions "))
    if asked != RESULTS:
        raise RuntimeError(f"results asked about: {asked}")
    for word in BANNED:
        if word in text:
            raise RuntimeError(f"the source declares an assumption: {word}")
    for piece in STATED:
        if piece not in text:
            raise RuntimeError(f"statement changed: {piece}")


def prepare(tmp):
    coqc = check_root.prepare(tmp)
    code, report = check_root.compile_root(tmp, coqc, (HERE / "Root.v").read_text())
    if code:
        raise RuntimeError(report)
    return coqc


def compile_text(tmp, coqc, text):
    (tmp / "RootPremises.v").write_text(text, encoding="utf-8")
    done = subprocess.run([*coqc, "RootPremises.v"], cwd=tmp, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return done.returncode, done.stdout


def check(tmp, coqc=None):
    text = source()
    stated(text)
    coqc = coqc or prepare(tmp)
    code, report = compile_text(tmp, coqc, text)
    lines = [line for line in report.splitlines() if line.strip()]
    if code or lines != ["Closed under the global context"] * len(RESULTS):
        raise RuntimeError(report)
    subprocess.run(["coqchk", "-silent", "-R", "kernel", "Kernel", "RootPremises"],
                   cwd=tmp, check=True)
    print(KEY % len(RESULTS), flush=True)
    return coqc


if __name__ == "__main__":
    with TemporaryDirectory(prefix="root-premises-") as directory:
        check(Path(directory))
    sys.exit(0)
