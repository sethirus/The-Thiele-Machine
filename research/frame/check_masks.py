"""Replay the two decisions using the boxed memory and the uniform substitution test."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from .check_width import CHECKS, EXTRA, HERE, LEAN, PROTOCOL, VOTES, report
else:
    from check_width import CHECKS, EXTRA, HERE, LEAN, PROTOCOL, VOTES, report


BASE = CHECKS | VOTES | PROTOCOL | EXTRA
FINISH = {
    "MaskCap": ("compare", "card"),
    "MaskRound": ("square", "joint", "innerScore", "total", "washed", "nextLayer"),
    "MaskBlock": ("one", "block", "capped", "result"),
    "MaskCount": ("actual", "uniform", "count", "table", "tail", "watch", "ring"),
    "MaskSteps": ("power", "bound", "certificate"),
    "Exchange": ("twice", "back", "complement", "bad", "last"),
    "Parity": ("twice", "zero", "add", "rounds", "lower", "protocol"),
    "MaskDecision": ("ruleOut", "acceptCards", "halves", "store", "useLine", "three"),
}


TOTALS = ("rows44", "rows39", "rows40", "rows41", "loss87", "loss89")
NUMBERS = {
    "MaskIntegers": ("sum", "ratio", "chance", *TOTALS),
    "MaskPadding": ("one", "fewer", "ceiling"),
    "MaskNumbers": ("row", "first", "second", "third"),
    "MaskCards": ("refuse", "reader", "minimum", "memory", "strict"),
    "Million": ("reject", "interval", "bounds", "twoHalves"),
}


def expected(module, statement):
    if module == "MaskIntegers" and statement in TOTALS:
        return f"'MaskIntegers.{statement}' depends on axioms: [propext]"
    if (module, statement) == ("Exchange", "twice"):
        return "'Exchange.twice' depends on axioms: [propext, Quot.sound]"
    return report(module, statement)


def check(directory, modules):
    env = dict(os.environ, LEAN_PATH=str(directory))
    for name, statements in modules.items():
        result = subprocess.run(
            ["lake", "env", "lean", "--root", str(HERE),
             "-o", str(Path(directory) / f"{name}.olean"), str(HERE / f"{name}.lean")],
            cwd=LEAN, env=env, stdout=subprocess.PIPE, text=True, check=True,
        )
        if result.stdout.splitlines() != [expected(name, claim) for claim in statements]:
            raise RuntimeError(f"Unexpected proof report for {name}:\n" + result.stdout)
        print(f"{name} checked {len(statements)} reports.", flush=True)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="masks-") as tmp:
        check(tmp, BASE | FINISH | NUMBERS)
    print("Checked both million-round bounds from the two job definitions.")
