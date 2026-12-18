"""Replay OnePress.lean: one press of the room law of row 92d is the
ticket count that Forced.v proves in Coq.

Started from every state, with one press and one row of outside room, a
working wiring exists exactly when no button sends more states to one
state than it has ticket choices.
"""

import os
import re
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / "monograph/checks/lean"
EXPECTED = ["'OutsideRoom.one_press_needs_the_fan' depends on axioms: "
            "[propext, Classical.choice, Quot.sound]"]
STATED = (
    "    (∃ F, Works (univ : Finset S) f k 1 1 F) ↔\n"
    "      ∀ a y, (univ.filter fun x => f a x = y).card ≤ k a := by",
    "  rw [exact_room (univ : Finset S) f k pos univ_nonempty 1 1]",
)
BANNED = r"\b(sorry|axiom|admit|native_decide|unsafe|implemented_by)\b"
KEY = "OnePress: one result with Lean's standard axioms only."


def source():
    return (HERE / "OnePress.lean").read_text(encoding="utf-8")


def stated(text):
    code = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
    found = re.search(BANNED, code)
    if found:
        raise RuntimeError(f"the source declares an assumption: {found.group(0)}")
    for piece in STATED:
        if piece not in text:
            raise RuntimeError(f"statement changed: {piece}")


def run(tmp, args):
    return subprocess.run(["lake", "env", "lean", "--root", str(HERE), *args], cwd=LEAN,
                          env=dict(os.environ, LEAN_PATH=str(tmp)), text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def prepare(tmp):
    done = run(tmp, ["-o", str(tmp / "OutsideRoom.olean"), str(HERE / "OutsideRoom.lean")])
    if done.returncode:
        raise RuntimeError(done.stdout)


def compile_text(tmp, text):
    path = tmp / "OnePress.lean"
    path.write_text(text, encoding="utf-8")
    done = run(tmp, [str(path)])
    return done.returncode, done.stdout


def check(tmp, text=None):
    text = source() if text is None else text
    stated(text)
    code, report = compile_text(tmp, text)
    if code or report.splitlines() != EXPECTED:
        raise RuntimeError(report)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="one-press-") as directory:
        tmp = Path(directory)
        prepare(tmp)
        check(tmp)
        print(KEY, flush=True)
    sys.exit(0)
