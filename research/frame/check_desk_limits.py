"""Fresh replay of the two interfaces and the two long-run laws in Chapter 21."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LEAN = ROOT / "monograph/checks/lean"
REPORTS = {
    "OutsideRoom": ("lower", "button", "exact_room", "deskCounts"),
    "QuantumDesk": ("arrivals", "lift_model", "exact"),
    "DeskLoss": ("bound", "cap", "minimax"),
    "DeskForever": ("criterion", "integerize", "real_test"),
    "DeskRate": ("exists_rate", "upper", "scaling"),
    "FixedWheel": ("lasting", "test"),
    "KrausDesk": ("envelope", "trials", "exact"),
    "Degree": ("sandwich", "bounds", "quadratic"),
    "ReserveGap": ("formula", "small", "attain", "minimum"),
}


def replay(tmp):
    shutil.copy(HERE / "DeskCounts.v", tmp)
    report = subprocess.check_output(["coqc", "-q", "DeskCounts.v"], cwd=tmp, text=True)
    if report.splitlines() != ["Closed under the global context"] * 5:
        raise RuntimeError(report)
    subprocess.run(["coqchk", "-silent", "DeskCounts"], cwd=tmp, check=True)
    # CI gets a mathlib cache. A selective local build may lack Fekete's lemma.
    subprocess.run(["lake", "build", "Mathlib.Analysis.Subadditive"], cwd=LEAN, check=True)
    env = dict(os.environ, LEAN_PATH=str(tmp))
    for module, names in REPORTS.items():
        result = subprocess.run(
            ["lake", "env", "lean", "--root", str(HERE), "-o", str(tmp / (module+".olean")),
             str(HERE / (module+".lean"))],
            cwd=LEAN, env=env, stdout=subprocess.PIPE, text=True,
        )
        expected = [
            f"'{module}.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            for name in names
        ]
        if result.returncode or result.stdout.splitlines() != expected:
            raise RuntimeError(f"Unexpected proof report for {module}\n" + result.stdout)
        print(result.stdout, end="", flush=True)
    subprocess.run([sys.executable, "-m", "pytest", "-q", "--strict-backends", "--require-passes",
                    "tests/test_book_ledger.py", "tests/test_desk_limits.py",
                    "tests/test_desk_certificates.py"], check=True, cwd=ROOT)
    for row, slug in zip("efgh", ("quantum-desk", "desk-loss", "desk-forever", "desk-rate")):
        print(f"X:thiele_machine_math_spec:spec:{slug}")
        print(f"L-92{row}")


if __name__ == "__main__":
    with TemporaryDirectory(prefix="desk-limits-") as directory:
        replay(Path(directory))
