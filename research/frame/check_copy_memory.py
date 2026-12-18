"""Replay CopyMemory.v: a three-copy memory in the closed world.

Noise on the whole loses nothing, the copies alone cannot tell where
they started, and the stored bit does not stay, so a memory is not a
Thiele machine.  Correction to the majority sends four states to one,
needs four blank outside states, two bits, and four are enough.
"""

import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from . import check_closed

HERE = Path(__file__).resolve().parent
RESULTS = (
    "noise_on_the_whole_is_lossless",
    "noise_hides_the_start",
    "the_stored_bit_does_not_stay",
    "correction_sends_four_to_one",
    "correction_needs_four_blank_outside_states",
    "four_blank_outside_states_are_enough",
    "correction_repairs_one_flip",
    "two_flips_are_beyond_one_correction",
)
STATED = (
    "  | (a, b, c), (x, y, z) => (xorb a x, xorb b y, xorb c z)",
    "  match v with (a, b, c) => (a && b) || (b && c) || (a && c) end.",
    "Definition correct (v : copies) : copies := stored (majority v).",
    "  (flip (fst p) (snd p), snd p) = (flip (fst q) (snd q), snd q) -> p = q.",
    "  exists e e', flip u e = flip v e'.",
    "  fan box all_copies copies_dec tt = 4 /\\ Nat.log2_up 4 = 2.",
    "  (forall a b, h (a, e0) = h (b, e0) -> a = b) ->\n  4 <= length outs.",
    "  exists g : copies -> nat, (forall s, g s < 4) /\\",
    "  weight e <= 1 -> correct (flip (stored b) e) = stored b.",
)
BANNED = ("Axiom", "Admitted", "Parameter", "Conjecture")
KEY = "CopyMemory: %d results closed under the global context; coqchk passed."


def source():
    return (HERE / "CopyMemory.v").read_text(encoding="utf-8")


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
    coqc = check_closed.prepare(tmp)
    shutil.copy(HERE / "Closed.v", tmp)
    subprocess.run([*coqc, "Closed.v"], cwd=tmp, check=True, stdout=subprocess.DEVNULL)
    return coqc


def compile_copy_memory(tmp, coqc, text):
    (tmp / "CopyMemory.v").write_text(text, encoding="utf-8")
    done = subprocess.run([*coqc, "CopyMemory.v"], cwd=tmp, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return done.returncode, done.stdout


def check(tmp, coqc=None):
    text = source()
    stated(text)
    coqc = coqc or prepare(tmp)
    code, report = compile_copy_memory(tmp, coqc, text)
    if code or report.splitlines() != ["Closed under the global context"] * len(RESULTS):
        raise RuntimeError(report)
    subprocess.run(["coqchk", "-silent", "-R", "kernel", "Kernel", "Forced", "Closed", "CopyMemory"],
                   cwd=tmp, check=True)
    print(KEY % len(RESULTS), flush=True)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="copy-memory-") as directory:
        check(Path(directory))
    sys.exit(0)
