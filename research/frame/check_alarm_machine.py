"""Recompile the alarm as a machine: its membership, its clock as a bound on
the total price, and the laws of every machine applied to it."""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

if __package__:
    from .check_connected import order
    from .check_machine import STANDARD, line
    from .check_two_budgets import HERE, LEAN
else:
    from check_connected import order
    from check_machine import STANDARD, line
    from check_two_budgets import HERE, LEAN

MODULE = "AlarmMachine"
REPORTS = {
    "AlarmMachine.member": STANDARD,
    "AlarmMachine.every_check_raises": STANDARD,
    "AlarmMachine.bill": STANDARD,
    "AlarmMachine.risk": STANDARD,
    "AlarmMachine.checks_paid": STANDARD,
    "AlarmMachine.clock": STANDARD,
    "AlarmMachine.law": STANDARD,
}
# The law must be stated on the machine and pass through the root theorem.
STATED = (
    "abbrev alarm (p : Prob) : System ℝ where",
    "(alarm p).Member (fun q => q = 0) ∧",
    "have r := (alarm p).root m",
    "have z := Alarm.clock hp half a pos (by rw [e]; exact ok)",
)
BANNED = ("sorry", "axiom ", "admit", "native_decide")


def compile_one(tmp, module, text=None):
    """Compile one module against what is already in tmp."""
    source = HERE / (module.replace(".", "/") + ".lean")
    if text is not None:
        source = Path(tmp) / "changed" / f"{module}.lean"
        source.parent.mkdir(exist_ok=True)
        source.write_text(text)
    out = Path(tmp) / (module.replace(".", "/") + ".olean")
    out.parent.mkdir(parents=True, exist_ok=True)
    if text is not None:
        out = Path(tmp) / "changed" / f"{module}.olean"
    done = subprocess.run(
        ["lake", "env", "lean", "--root", str(source.parent if text is not None else HERE),
         "-o", str(out), str(source)],
        cwd=LEAN, env=dict(os.environ, LEAN_PATH=str(tmp)), text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return done.returncode, done.stdout


def imports(tmp, module=MODULE, done=()):
    """Compile every local module the given one imports, in order."""
    modules = [name for name in order(module, [])[:-1] if name not in done]
    for name in modules:
        source = (HERE / (name.replace(".", "/") + ".lean")).read_text()
        for word in BANNED:
            if word in source:
                raise RuntimeError(f"{name}.lean contains {word.strip()}")
        code, out = compile_one(tmp, name)
        if code:
            raise RuntimeError(f"{name} did not compile:\n{out[-2000:]}")
    return modules


def stated(module=MODULE, texts=STATED):
    source = (HERE / f"{module}.lean").read_text()
    for word in BANNED:
        if word in source:
            raise RuntimeError(f"{module}.lean contains {word.strip()}")
    for text in texts:
        if source.count(text) != 1:
            raise RuntimeError(f"{module}.lean lacks: {text}")


def report(tmp, module, reports):
    """Compile the module and compare what it prints with the pinned report."""
    code, out = compile_one(tmp, module)
    expected = [line(name, axioms) for name, axioms in reports.items()]
    if code or out.splitlines() != expected:
        raise RuntimeError(f"Unexpected proof report for {module}:\n{out}")
    print(f"{module} checked {len(reports)} reports.", flush=True)


def check(tmp):
    stated()
    modules = imports(tmp)
    if "Machine" not in modules or "Alarm" not in modules:
        raise RuntimeError("the alarm machine must import both the machine and the alarm")
    print(f"Compiled {len(modules)} imported modules.", flush=True)
    report(tmp, MODULE, REPORTS)
    print("The alarm is a member of the machine and its clock bounds the total price of its runs.")


if __name__ == "__main__":
    with TemporaryDirectory(prefix="alarm-machine-") as directory:
        check(directory)
    sys.exit(0)
