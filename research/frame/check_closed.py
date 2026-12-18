"""Replay Closed.v: the closed lossless world comes first.

A finite world that loses nothing settles nothing.  A part of a larger
world that settles something needs room outside: none at all if the
outside is finite and the whole loses nothing anywhere, and exactly as
many blank outside states as the most states its move sends to one if
the outside starts blank.  With an endless outside every finite machine
is part of a lossless world.  The definition of Chapter 0 follows.
"""

import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from . import check_root

HERE = Path(__file__).resolve().parent
RESULTS = (
    "a_closed_world_settles_nothing",
    "a_finite_lossless_whole_does_not_merge",
    "blank_room_covers_the_merge",
    "a_rise_needs_two_blank_outside_states",
    "fresh_room_is_enough",
    "every_machine_is_part_of_a_lossless_world",
    "the_definition_follows_from_the_world",
)
STATED = (
    "Definition lossless : Prop := forall i, ax_step_injective X i.",
    "  ax_grows (X:=X) -> lossless -> ~ ax_distinction X starts.",
    "Hypothesis part_sees_itself : forall s e, fst (h (s, e)) = step s i.",
    "  NoDup outs -> (forall p q, h p = h q -> p = q) -> (exists e, In e outs) ->\n"
    "  ax_step_injective X i.",
    "  (forall a b, h (a, e0) = h (b, e0) -> a = b) ->\n"
    "  fan X all eq_dec i <= length outs.",
    "  (forall a b, h (a, e0) = h (b, e0) -> a = b) -> 2 <= length outs.",
    "  exists g : St -> nat, (forall s, g s < fan X all eq_dec i) /\\\n"
    "    forall a b, (step a i, g a) = (step b i, g b) -> a = b.",
    "  exists h : St * nat -> St * nat,\n"
    "    (forall p q, h p = h q -> p = q) /\\ forall s n, fst (h (s, n)) = step s i.",
    "  ax_thiele (forced X all eq_dec) starts /\\\n"
    "  (forall s i, ax_exits (X:=X) s i -> 2 <= fan X all eq_dec i) /\\\n"
    "  ~ lossless.",
)
BANNED = ("Axiom", "Admitted", "Parameter", "Conjecture")
KEY = "Closed: %d results closed under the global context; coqchk passed."


def source():
    return (HERE / "Closed.v").read_text(encoding="utf-8")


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
    shutil.copy(HERE / "Forced.v", tmp)
    subprocess.run([*coqc, "Forced.v"], cwd=tmp, check=True, stdout=subprocess.DEVNULL)
    return coqc


def compile_closed(tmp, coqc, text):
    (tmp / "Closed.v").write_text(text, encoding="utf-8")
    done = subprocess.run([*coqc, "Closed.v"], cwd=tmp, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return done.returncode, done.stdout


def check(tmp, coqc=None):
    text = source()
    stated(text)
    coqc = coqc or prepare(tmp)
    code, report = compile_closed(tmp, coqc, text)
    if code or report.splitlines() != ["Closed under the global context"] * len(RESULTS):
        raise RuntimeError(report)
    subprocess.run(["coqchk", "-silent", "-R", "kernel", "Kernel", "Forced", "Closed"],
                   cwd=tmp, check=True)
    print(KEY % len(RESULTS), flush=True)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="closed-") as directory:
        check(Path(directory))
    sys.exit(0)
