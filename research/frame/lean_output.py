"""Run Lean through lake and return what it prints.

The Lean job applies the pinned quantumInfo-ci.patch before lake build, and
lake then reports the modified checkout on stderr. That one notice is
accepted and dropped. It is never a proof report. Any other diagnostic on
stderr is appended to the output, so a comparison with the expected reports
fails."""
import subprocess
import sys
from pathlib import Path

LEAN = Path(__file__).resolve().parents[2] / "monograph/checks/lean"
PATCH_NOTICE = (f"warning: quantumInfo: repository '{LEAN / '.lake/packages/quantumInfo'}' "
                "has local changes")


def lean_run(command, **options):
    done = subprocess.run(command, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, **options)
    diagnostics = done.stderr or ""
    if diagnostics:
        print(diagnostics, file=sys.stderr, end="")
    output = done.stdout
    if diagnostics.splitlines() not in ([], [PATCH_NOTICE]):
        output += diagnostics
    return subprocess.CompletedProcess(command, done.returncode, output, "")
