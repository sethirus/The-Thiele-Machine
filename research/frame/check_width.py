"""Check the common width bounds using the actual alarm and storage models."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from .check_refill import CHECKS, HERE, LEAN, PROTOCOL, VOTES, report
    from .check_two_budgets import CARDS, CLOCKS
else:
    from check_refill import CHECKS, HERE, LEAN, PROTOCOL, VOTES, report
    from check_two_budgets import CARDS, CLOCKS


EXTRA = {
    **{name: CARDS[name] for name in ("Mask", "Alphabet", "Shortage", "Watch", "Words", "Rivals")},
    "Alarm": CLOCKS["Alarm"],
    "FairWidth": ("square", "fair", "variance", "likelihood", "middle"),
    "WidthTest": ("self", "gram", "expand", "pay", "hit", "bound"),
    "WidthClock": ("step", "ceiling", "clock"),
    "WidthBell": ("caps", "read", "ring", "ceiling"),
    "WidthLaw": ("either", "lower", "together"),
    "WidthLimit": ("attained", "leading"),
}


def main():
    with TemporaryDirectory(prefix="width-") as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        for name, statements in (CHECKS | VOTES | PROTOCOL | EXTRA).items():
            result = subprocess.run(
                ["lake", "env", "lean", "--root", str(HERE),
                 "-o", str(Path(tmp) / f"{name}.olean"), str(HERE / f"{name}.lean")],
                cwd=LEAN, env=env, stdout=subprocess.PIPE, text=True,
            )
            expected = [report(name, claim) for claim in statements]
            if result.returncode or result.stdout.splitlines() != expected:
                raise RuntimeError(f"Unexpected proof report for {name}:\n" + result.stdout)
            print(f"{name} checked {len(statements)} reports.", flush=True)
    print("Checked both minimum-width limits and their common leading coefficient.")


if __name__ == "__main__":
    main()
