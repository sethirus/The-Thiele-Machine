"""Replay the second fixed wheel from sources and check each theorem report."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from .check_desk_limits import HERE, LEAN, REPORTS
else:
    from check_desk_limits import HERE, LEAN, REPORTS


MODULES = ("OutsideRoom", "DeskForever", "FixedWheel", "ReserveGap",
           "ReserveDesk", "TwoSettings", "TwoWheel")
NAMES = ("reading", "graph", "construct", "whole", "fractional", "size", "difference", "example23")


def verify(module, report):
    expected = []
    for name in NAMES if module == "TwoWheel" else REPORTS[module]:
        axioms = "propext, Classical.choice, Quot.sound"
        if name == "reading":
            axioms = "propext, Quot.sound"
        expected.append(f"'{module}.{name}' depends on axioms: [{axioms}]")
    if report.splitlines() != expected:
        raise RuntimeError(f"Unexpected report from {module}\n{report}")


def replay():
    with TemporaryDirectory(prefix="two-wheel-") as tmp:
        for module in MODULES:
            output = subprocess.check_output(
                ["lake", "env", "lean", "--root", str(HERE), "-o",
                 str(Path(tmp) / f"{module}.olean"), str(HERE / f"{module}.lean")],
                cwd=LEAN, env=dict(os.environ, LEAN_PATH=tmp), text=True)
            verify(module, output)
            print(module, "checked", flush=True)


if __name__ == "__main__":
    replay()
