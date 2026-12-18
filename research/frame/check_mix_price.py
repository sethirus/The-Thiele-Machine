"""Replay MixPrice.v: on the register game, a move merges two states
exactly when the card charges for it, with no exception."""

import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from . import check_root_mix

HERE = Path(__file__).resolve().parent
RESULTS = (
    "the_mix_card_is_its_table",
    "erase_merges_exactly_inside",
    "keep_merges_with_a_register",
)
STATED = (
    "  merges_on (fun _ => True) x <-> mix_cost x = 1.",
    "  merges_on (fun R => length R = n) (Erase i) <-> i < n.",
    "  merges_on (fun R => length R = n) Keep <-> 1 <= n.",
    "Definition merges_on (rows : list N -> Prop) (x : minstr) : Prop :=\n"
    "  exists s t, rows (fst s) /\\ rows (fst t) /\\ s <> t /\\\n"
    "              mix_step target s x = mix_step target t x.",
)
BANNED = ("Axiom", "Admitted", "Parameter", "Conjecture", "Hypothesis")
KEY = "MixPrice: %d results closed under the global context; coqchk passed."


def source():
    return (HERE / "MixPrice.v").read_text(encoding="utf-8")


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
    coqc = check_root_mix.prepare(tmp)
    code, report = check_root_mix.compile_file(
        tmp, coqc, "RootMix.v", (HERE / "RootMix.v").read_text(encoding="utf-8"))
    if code:
        raise RuntimeError(report)
    return coqc


def compile_text(tmp, coqc, text):
    (tmp / "MixPrice.v").write_text(text, encoding="utf-8")
    done = subprocess.run([*coqc, "MixPrice.v"], cwd=tmp, text=True,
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
    subprocess.run(["coqchk", "-silent", "-R", "kernel", "Kernel", "MixPrice"],
                   cwd=tmp, check=True)
    print(KEY % len(RESULTS), flush=True)
    return coqc


if __name__ == "__main__":
    with TemporaryDirectory(prefix="mix-price-") as directory:
        check(Path(directory))
    sys.exit(0)
