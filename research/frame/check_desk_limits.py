"""Fresh replay of the outside-room results in Chapter 21."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

if __package__:
    from .check_button_room import DEPS, KERNEL
else:
    from check_button_room import DEPS, KERNEL


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LEAN = ROOT / "monograph/checks/lean"
REPORTS = {
    "OutsideRoom": ("lower", "button", "exact_room", "deskCounts"),
    "QuantumDesk": ("arrivals", "lift_model", "exact"),
    "DeskLoss": ("bound", "cap", "minimax"),
    "DeskForever": ("criterion", "integerize", "real_test"),
    "DeskRate": ("exists_rate", "upper", "scaling"),
    "DeskThreshold": ("balance", "cover", "below", "construct", "budget", "threshold",
                      "stable", "accessible", "finite"),
    "DeskPolicy": ("limitRow", "scale", "mono", "stay", "fixed", "unit", "boundary", "eigen"),
    "DeskSpectrum": ("attained", "upper", "maximum"),
    "MarkedWalk": ("doubles", "upper", "polynomial", "classification"),
    "FixedWheel": ("lasting", "test"),
    "KrausDesk": ("envelope", "trials", "exact"),
    "Degree": ("sandwich", "bounds", "quadratic"),
    "DeskDiscount": ("solve", "recurring"),
    "DeskRational": ("sign", "localLaw", "readRow", "cramer", "readPoly", "multiply", "vanish", "convertSheet", "stationary"),
    "DeskClip": ("first", "zero", "plus", "minus", "times", "drop", "shift", "large", "preserve", "offset", "order"),
    "DeskColumns": ("addRows", "extractRow", "extract", "columns", "critical"),
    "DeskRound": ("add", "times", "total", "compare", "equal", "exactNat", "approximate", "whole"),
    "DeskCritical": ("trim", "certificate", "classification"),
    "DeskProfile": ("extra", "nonzero", "profile"),
    "DeskWave": ("collect", "shift", "lead", "upperRow", "orderRow", "combine", "size", "cover", "rounded", "upper", "follows", "lower"),
    "DeskGrowth": ("ceiling", "floorBound", "classification"),
    "DeskShape": ("support", "shape"),
    "StationaryPlay": ("adaptive", "shift", "dominate", "stationary", "comparison", "overhead", "sameTime",
                       "simultaneous", "clearRows"),
    "DeskResolvent": ("source", "comparison"),
    "DeskSeries": ("collect", "weighted", "best", "constant"),
    "DeskPole": ("upper", "lower", "order", "unique", "rule"),
    "ReserveGap": ("formula", "small", "attain", "minimum"),
    "TwoSettings": ("attainTwo", "minimumTwo"),
    "EqualDenominator": ("common", "exact", "denominator", "fractional"),
    "ReserveDesk": ("reading", "machine", "lower", "construct", "fractions", "gap"),
}


def replay(tmp):
    shutil.copy(HERE / "DeskCounts.v", tmp)
    report = subprocess.check_output(["coqc", "-q", "DeskCounts.v"], cwd=tmp, text=True)
    if report.splitlines() != ["Closed under the global context"] * 6:
        raise RuntimeError(report)
    kernel = tmp / "kernel"
    kernel.mkdir()
    flags = ["-R", "kernel", "Kernel"]
    for module in DEPS:
        src = KERNEL / (module + ".v")
        shutil.copy(src, kernel)
        subprocess.run(["coqc", "-q", *flags, f"kernel/{src.name}"], cwd=tmp,
                       check=True, stdout=subprocess.DEVNULL)
    shutil.copy(HERE / "ReserveButtons.v", tmp)
    report = subprocess.check_output(["coqc", "-q", *flags, "ReserveButtons.v"], cwd=tmp, text=True)
    if report.splitlines() != ["Closed under the global context"]:
        raise RuntimeError(report)
    subprocess.run(["coqchk", "-silent", *flags, "DeskCounts", "ReserveButtons"], cwd=tmp, check=True)
    # CI gets a mathlib cache. A selective local build may lack Fekete's lemma.
    subprocess.run(["lake", "build", "Mathlib.Analysis.Subadditive",
                    "Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff",
                    "Mathlib.Topology.Algebra.Polynomial"], cwd=LEAN, check=True)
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
        if module == "ReserveDesk":
            expected[0] = "'ReserveDesk.reading' depends on axioms: [propext, Quot.sound]"
        if module == "EqualDenominator":
            expected[2] = "'EqualDenominator.denominator' depends on axioms: [propext, Quot.sound]"
        if result.returncode or result.stdout.splitlines() != expected:
            raise RuntimeError(f"Unexpected proof report for {module}\n" + result.stdout)
        print(result.stdout, end="", flush=True)
    subprocess.run([sys.executable, "-m", "pytest", "-q", "--strict-backends", "--require-passes",
                    "tests/test_book_ledger.py", "tests/test_desk_limits.py",
                    "tests/test_stationary.py", "tests/test_stationary_play.py", "tests/test_desk_certificates.py", "tests/test_desk_threshold.py"], check=True, cwd=ROOT)
    # The two open obligations: the second fixed wheel, the comparison with
    # prior statements (exit 0 only when every clause is verified) and their tests.
    subprocess.run([sys.executable, "research/frame/check_two_wheel.py"], check=True, cwd=ROOT)
    subprocess.run([sys.executable, "research/frame/growth/prior/verify.py"], check=True, cwd=ROOT)
    subprocess.run([sys.executable, "-m", "pytest", "-q", "--strict-backends", "--require-passes",
                    "tests/test_growth_prior.py", "tests/test_two_wheel.py"], check=True, cwd=ROOT)
    print("X:thiele_machine_math_spec:spec:desk-threshold")
    print("X:thiele_machine_math_spec:spec:desk-spectrum")
    print("X:thiele_machine_math_spec:spec:desk-degree")
    print("X:thiele_machine_math_spec:spec:desk-pole")
    print("X:thiele_machine_math_spec:spec:desk-play")
    for row, slug in zip("efghij", (
            "quantum-desk", "desk-loss", "desk-forever", "desk-rate", "desk-reserve", "desk-paths")):
        print(f"X:thiele_machine_math_spec:spec:{slug}")
        print(f"L-92{row}")
    print("DESK-GROWTH")
    print("DESK-RESERVE")


if __name__ == "__main__":
    with TemporaryDirectory(prefix="desk-limits-") as directory:
        replay(Path(directory))
