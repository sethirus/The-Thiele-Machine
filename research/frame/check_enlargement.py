"""Replay scheduled supplies and their sealed-box bounds from source."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from .check_refill import CHECKS, HERE, LEAN, PROTOCOL, THEOREMS, VOTES, report
else:
    from check_refill import CHECKS, HERE, LEAN, PROTOCOL, THEOREMS, VOTES, report


SUPPLIES = {
    "Linked": THEOREMS["Linked"],
    **{name: VOTES[name] for name in ("Majority", "Vote", "Bank", "Move")},
    "OneReset": PROTOCOL["OneReset"],
    "Waiting": ("separate", "noise"),
    "Blocks": ("chain", "rename", "unit", "entry", "extend", "extend_unit"),
    "Keep": ("keep", "at_cell", "works"),
    "Issue": ("use",),
    "Retire": ("discard",),
    "Boundary": ("entropy", "start", "trace", "finish"),
    "Window": ("extend",),
    "Wipe": ("arrive", "correct", "replace"),
    "Flow": ("advance", "prefix_eq", "simulate_prefix", "simulate"),
    "Sheets": ("bill", "many", "one", "fair"),
}


def main():
    with TemporaryDirectory(prefix="enlargement-") as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        for name, statements in (CHECKS | SUPPLIES).items():
            result = subprocess.run(
                ["lake", "env", "lean", "--root", str(HERE),
                 "-o", str(Path(tmp) / f"{name}.olean"), str(HERE / f"{name}.lean")],
                cwd=LEAN, env=env, stdout=subprocess.PIPE, text=True,
            )
            expected = [report(name, claim) for claim in statements]
            if result.returncode or result.stdout.splitlines() != expected:
                raise RuntimeError(f"Unexpected proof report for {name}:\n" + result.stdout)
            print(f"{name} checked {len(statements)} reports.", flush=True)
    print("Checked simulated deliveries, decoded states and the resulting supply bounds.")


if __name__ == "__main__":
    main()
