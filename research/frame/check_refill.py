"""Recheck both entropy bills from the actual local channels."""
import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from .check_two_budgets import HERE, LEAN, MIRROR, RETAINED, THEOREMS
else:
    from check_two_budgets import HERE, LEAN, MIRROR, RETAINED, THEOREMS

CHECKS = {
    **{name: THEOREMS[name] for name in (*MIRROR, *RETAINED)},
    "Refill": ("balance", "both", "paid"),
    "Delivery": ("clear", "cost", "total", "bills"),
}


VOTES = {
    **{name: THEOREMS[name] for name in
       ("Spill", "PairTest", "Majority", "Vote", "Bank", "Move", "Store", "Round", "Guarantee")},
    "NoteRoom": ("amounts", "total", "enough", "place"),
    "NoteSwap": ("twice", "after", "suffix", "renew"),
    "NextVote": ("step", "rounds", "target"),
}


PROTOCOL = {
    "OneReset": ("onCode", "cell", "joint", "wipe"),
    "NoteWire": ("one",),
    "ClearNote": ("followed", "realizes", "idle", "addr_inj", "scrub"),
    "SaveNote": ("zero", "basis", "closing", "free", "cleanIdx", "opened", "packed", "turn"),
    "RefillRun": ("count", "fixed", "finite"),
    "Length": ("threshold", "roundUp", "choose"),
    "RefillSize": ("need", "enough", "order"),
}


def report(module, name):
    # Some proofs require fewer foundational axioms. Pin the exact list.
    axioms = {
        "NoteSwap.suffix": "[propext, Quot.sound]",
        "ClearNote.addr_inj": "[Quot.sound]",
    }.get(f"{module}.{name}", "[propext, Classical.choice, Quot.sound]")
    return f"'{module}.{name}' depends on axioms: {axioms}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--votes", action="store_true",
                      help="Check the supply calculation and conditional voting guarantee")
    mode.add_argument("--both", action="store_true",
                      help="Prove both directions in the same model, including the reset channels")
    args = parser.parse_args()
    checks = CHECKS | VOTES | PROTOCOL if args.both else VOTES if args.votes else CHECKS
    with TemporaryDirectory(prefix="refill-") as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        for module, names in checks.items():
            result = subprocess.run(
                ["lake", "env", "lean", "--root", str(HERE),
                 "-o", str(Path(tmp) / f"{module}.olean"), str(HERE / f"{module}.lean")],
                cwd=LEAN, env=env, stdout=subprocess.PIPE, text=True,
            )
            expected = [report(module, name) for name in names]
            if result.returncode or result.stdout.splitlines() != expected:
                raise RuntimeError(f"Unexpected proof report for {module}:\n" + result.stdout)
            print(f"{module} checked {len(names)} reports.", flush=True)
    if args.both:
        print("Checked the simultaneous orders for live width and supply at fixed noise and target.")
    elif args.votes:
        print("Checked the counts, swaps and conditional score. Channel realization remains separate.")
    else:
        print("Checked the finite lower bounds. This does not check the recycling protocol.")


if __name__ == "__main__":
    main()
