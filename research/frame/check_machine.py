"""Recompile the machine's definition and the root theorem in Lean."""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

if __package__:
    from .check_two_budgets import HERE, LEAN
else:
    from check_two_budgets import HERE, LEAN

STANDARD = "[propext, Classical.choice, Quot.sound]"
REPORTS = {
    "Machine": {
        "System.no_return": None,
        "System.floor": STANDARD,
        "System.raise_merges": STANDARD,
        "System.toll_on_the_merge": STANDARD,
        "System.no_finite_room": STANDARD,
        "System.room_for_turns": STANDARD,
        "System.root": STANDARD,
        "latch_member": STANDARD,
        "freeLatch_not_member": STANDARD,
    },
}
# The parts of the member's definition, each with the kernel's clause.
CLAUSES = {
    "State : Type v": "ax_state : Type",
    "Instr : Type w": "ax_instr : Type",
    "step : State → Instr → State": "ax_step : ax_state -> ax_instr -> ax_state",
    "cost : Instr → ℕ": "ax_cost : ax_instr -> nat",
    "read : State → A": "ax_rec : ax_state -> A",
    "def Exits (s : X.State) (i : X.Instr) : Prop := ¬ X.read (X.step s i) ≤ X.read s":
        "~ bp_le P (ax_rec A P X (ax_step A P X s i)) (ax_rec A P X s)",
    "def Toll : Prop := ∀ s i, X.Exits s i → 1 ≤ X.cost i":
        "forall s i, ax_exits s i -> ax_cost A P X i >= 1",
    "def Grows : Prop := ∀ s i, X.read s ≤ X.read (X.step s i)":
        "forall s i, bp_le P (ax_rec A P X s) (ax_rec A P X (ax_step A P X s i))",
    "∃ s tr, starts s ∧ ¬ X.read (X.run tr s) ≤ X.read s":
        "~ bp_le P (ax_rec A P X (ax_run tr s)) (ax_rec A P X s)",
    "X.Toll ∧ X.Grows ∧ X.Distinction starts":
        "ax_a2 (X := X) /\\ ax_grows (X := X) /\\ ax_distinction",
}
KERNEL = ("coq/kernel/foundation/AxCore.v", "coq/kernel/foundation/AxThiele.v")


def line(name, axioms):
    if axioms is None:
        return f"'{name}' does not depend on any axioms"
    return f"'{name}' depends on axioms: {axioms}"


def compile_module(tmp, module, text=None):
    source = HERE / f"{module}.lean"
    if text is not None:
        source = Path(tmp) / f"{module}.lean"
        source.write_text(text)
    done = subprocess.run(
        ["lake", "env", "lean", "--root", str(source.parent),
         "-o", str(Path(tmp) / f"{module}.olean"), str(source)],
        cwd=LEAN, env=dict(os.environ, LEAN_PATH=str(tmp)), text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return done.returncode, done.stdout


def clauses(root):
    """Every clause of the Lean definition and its kernel clause are in the sources."""
    lean = (HERE / "Machine.lean").read_text()
    kernel = " ".join(" ".join((root / name).read_text().split()) for name in KERNEL)
    for here, there in CLAUSES.items():
        if here not in lean:
            raise RuntimeError(f"Machine.lean lacks: {here}")
        if " ".join(there.split()) not in kernel:
            raise RuntimeError(f"the kernel lacks: {there}")


def check(tmp):
    clauses(HERE.parents[1])
    for module, reports in REPORTS.items():
        source = (HERE / f"{module}.lean").read_text()
        for word in ("sorry", "axiom ", "admit", "native_decide"):
            if word in source:
                raise RuntimeError(f"{module}.lean contains {word.strip()}")
        code, out = compile_module(tmp, module)
        expected = [line(name, axioms) for name, axioms in reports.items()]
        if code or out.splitlines() != expected:
            raise RuntimeError(f"Unexpected proof report for {module}:\n{out}")
        print(f"{module} checked {len(reports)} reports.", flush=True)
    print("The machine's definition matches the kernel clause by clause and the root theorem holds in Lean.")


if __name__ == "__main__":
    with TemporaryDirectory(prefix="machine-") as directory:
        check(directory)
    sys.exit(0)
