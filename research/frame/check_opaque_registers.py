"""Replay OpaqueRegisters.v: registers that hold chain values whole.

A register is blank or holds the value at one index of a chain.  The
machine may step, undo a step, copy, undo a copy and swap for free, and
may wipe a register for 1.  The file replayed here proves that the set
of indices held moves as the pennies of the strip game move, so the
penny wall of ch22_toll.v bounds the registers, and that the registers
reach that wall.  It is a reduction to the penny game.
"""

import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
GAME = (
    ROOT / "coq/kernel/nfi/UniversalCertificationCost.v",
    ROOT / "monograph/checks/ch22_toll.v",
)
RESULTS = (
    "the_board_is_good",
    "a_free_move_is_at_most_one_free_penny_move",
    "a_wipe_is_at_most_one_penny_move",
    "a_program_is_a_penny_play",
    "opaque_registers_stay_under_the_penny_wall",
    "no_moment_of_a_program_passes_the_wall",
    "one_opaque_register_holds_only_the_first_value",
    "a_penny_play_is_a_program",
    "opaque_registers_reach_the_penny_wall",
)
STATED = (
    "Definition get (j : nat) (rs : list nat) : nat := nth j rs 0.",
    "Fixpoint put (j v : nat) (rs : list nat) {struct rs} : list nat :=\n"
    "  match rs, j with\n"
    "  | [], _ => []\n"
    "  | _ :: r, 0 => v :: r\n"
    "  | x :: r, S i => x :: put i v r\n"
    "  end.",
    "Inductive source : Type :=\n"
    "| Input\n"
    "| Held (i : nat).",
    "Definition ready (s : source) (rs : list nat) : bool :=\n"
    "  match s with Input => true | Held i => negb (get i rs =? 0) end.",
    "Definition index (s : source) (rs : list nat) : nat :=\n"
    "  match s with Input => 0 | Held i => get i rs end.",
    "Inductive rmove : Type :=\n"
    "| Step (s : source) (j : nat)\n"
    "| Unstep (s : source) (j : nat)\n"
    "| Copy (i j : nat)\n"
    "| Uncopy (i j : nat)\n"
    "| Swap (i j : nat)\n"
    "| Wipe (j : nat).",
    "Definition press (rs : list nat) (m : rmove) : list nat :=\n"
    "  match m with\n"
    "  | Step s j =>\n"
    "      if ready s rs && (get j rs =? 0) then put j (S (index s rs)) rs else rs\n"
    "  | Unstep s j =>\n"
    "      if ready s rs && (get j rs =? S (index s rs)) then put j 0 rs else rs\n"
    "  | Copy i j =>\n"
    "      if negb (get i rs =? 0) && (get j rs =? 0) then put j (get i rs) rs else rs\n"
    "  | Uncopy i j =>\n"
    "      if negb (i =? j) && negb (get j rs =? 0) && (get i rs =? get j rs)\n"
    "      then put j 0 rs else rs\n"
    "  | Swap i j =>\n"
    "      if (i <? length rs) && (j <? length rs)\n"
    "      then put i (get j rs) (put j (get i rs) rs) else rs\n"
    "  | Wipe j => put j 0 rs\n"
    "  end.",
    "Definition price (m : rmove) : nat :=\n"
    "  match m with Wipe _ => 1 | _ => 0 end.",
    "Definition run (rs : list nat) (ms : list rmove) : list nat := fold_left press ms rs.",
    "Fixpoint bill (ms : list rmove) : nat :=\n"
    "  match ms with [] => 0 | m :: r => price m + bill r end.",
    "Definition blank (sp : nat) : list nat := repeat 0 sp.",
    "Fixpoint board (rs : list nat) : list nat :=\n"
    "  match rs with\n"
    "  | [] => []\n"
    "  | 0 :: r => board r\n"
    "  | v :: r => ins v (board r)\n"
    "  end.",
    "Theorem the_board_is_good rs : good (length rs) (board rs).",
    "Theorem a_free_move_is_at_most_one_free_penny_move rs m : price m = 0 ->\n"
    "  board (press rs m) = board rs \\/\n"
    "  exists k, mstep (length rs) (board rs) (Place k) (board (press rs m)) 0 \\/\n"
    "            mstep (length rs) (board rs) (Unplace k) (board (press rs m)) 0.",
    "Theorem a_wipe_is_at_most_one_penny_move rs j :\n"
    "  board (press rs (Wipe j)) = board rs \\/\n"
    "  mstep (length rs) (board rs) (Unplace (get j rs)) (board (press rs (Wipe j))) 0 \\/\n"
    "  mstep (length rs) (board rs) (Merge (get j rs)) (board (press rs (Wipe j))) 1.",
    "Theorem a_program_is_a_penny_play ms : forall rs, exists pms B,\n"
    "  play (length rs) (board rs) pms B (board (run rs ms)) /\\ B <= bill ms /\\\n"
    "  forall pre post, ms = pre ++ post ->\n"
    "    In (board (run rs pre)) (board rs :: trace (board rs) pms).",
    "Theorem opaque_registers_stay_under_the_penny_wall sp M ms j :\n"
    "  2 <= sp -> bill ms <= M ->\n"
    "  get j (run (blank sp) ms) <= 2 ^ sp - 1 + M * 2 ^ (sp - 2).",
    "Theorem no_moment_of_a_program_passes_the_wall sp M pre post j :\n"
    "  2 <= sp -> bill (pre ++ post) <= M ->\n"
    "  get j (run (blank sp) pre) <= 2 ^ sp - 1 + M * 2 ^ (sp - 2).",
    "Theorem one_opaque_register_holds_only_the_first_value ms j :\n"
    "  get j (run (blank 1) ms) <= 1.",
    "Fixpoint tidy (rs : list nat) : Prop :=\n"
    "  match rs with\n"
    "  | [] => True\n"
    "  | v :: r => (v = 0 \\/ ~ In v r) /\\ tidy r\n"
    "  end.",
    "Theorem a_penny_play_is_a_program sp c pms M c' : play sp c pms M c' ->\n"
    "  forall rs, tidy rs -> length rs = sp -> board rs = c ->\n"
    "  exists ms, length ms = length pms /\\ bill ms = M /\\\n"
    "             tidy (run rs ms) /\\ board (run rs ms) = c'.",
    "Theorem opaque_registers_reach_the_penny_wall sp M : 2 <= sp ->\n"
    "  exists ms j, bill ms = M /\\\n"
    "    get j (run (blank sp) ms) = 2 ^ sp - 1 + M * 2 ^ (sp - 2).",
)
BANNED = ("Axiom", "Admitted", "Parameter", "Hypothes", "Conjecture")
KEY = "OpaqueRegisters: %d results closed under the global context; coqchk passed."


def source():
    return (HERE / "OpaqueRegisters.v").read_text(encoding="utf-8")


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
    """Compile the penny game of the book.  It takes minutes."""
    coqc = ["coqc", "-q"]
    for src in GAME:
        shutil.copy(src, tmp)
        subprocess.run([*coqc, src.name], cwd=tmp, check=True,
                       stdout=subprocess.DEVNULL)
    return coqc


def compile_registers(tmp, coqc, text):
    (tmp / "OpaqueRegisters.v").write_text(text, encoding="utf-8")
    done = subprocess.run([*coqc, "OpaqueRegisters.v"], cwd=tmp, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return done.returncode, done.stdout


def check(tmp, coqc=None):
    text = source()
    stated(text)
    coqc = coqc or prepare(tmp)
    code, report = compile_registers(tmp, coqc, text)
    if code or report.splitlines() != ["Closed under the global context"] * len(RESULTS):
        raise RuntimeError(report)
    subprocess.run(["coqchk", "-silent", "OpaqueRegisters"], cwd=tmp, check=True)
    print(KEY % len(RESULTS), flush=True)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="opaque-registers-") as directory:
        check(Path(directory))
    sys.exit(0)
