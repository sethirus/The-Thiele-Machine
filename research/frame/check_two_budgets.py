"""Check the sealed memory bounds and deductions of draft 91d."""
import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / "monograph/checks/lean"
# Dependency order. No compiled file from a previous research run is needed.
THEOREMS = {
    "Bend": ("scale",),
    "Arc": ("arc",),
    "Shape": ("dial",),
    "Edge": ("dial",),
    "Site": ("site", "all"),
    "Linked": ("sealed_memory", "supplies", "one_pair_reserve"),
    "Secant": ("low", "cap"),
    "Squeeze": ("small", "exact_price"),
    "Tilt": ("test",),
    "Dial": ("pairs", "blind"),
    "Spill": ("effects", "negative", "balance", "loss", "monotone", "bounded",
              "retained", "advantage"),
    "PairTest": ("pt_one", "pairing", "channel", "local_loss", "fair_erase", "wash",
                 "swap", "square", "proj", "proj_bounds", "limits", "score", "starting",
                 "safe_two", "stays", "two_readings", "budget"),
    "Labels": ("pos", "entries", "weight", "state", "pairing", "unit", "cell", "through", "same"),
    "Events": ("event", "half", "telescope", "phases", "scaled"),
    "TwoBudgets": ("tilt", "mirror", "accumulate", "spill", "logarithmic", "upper"),
    "Majority": ("base_range", "blocks", "pairing", "paired", "notes", "mass", "tail"),
    "Vote": ("layer", "mixture", "orthogonal", "exchange", "read", "coherent", "wrong", "probability"),
    "Bank": ("inner", "gram", "full", "picked", "fits", "word", "entry"),
    "Move": ("seq", "reversible", "unitary", "unital", "renew", "drop", "return_bit"),
    "Store": ("layout", "restore", "initial", "nextSlot", "last"),
    "Round": ("cells", "idle", "density", "exact_score"),
    "Guarantee": ("sure", "before", "average", "step", "rounds"),
    "Attain": ("zeros", "sealed", "finite", "lower", "asymptotic"),
    "Joined": ("at_most", "payment", "ceiling", "upper"),
    "Parallel": ("reflexive", "solve", "split", "square", "clip"),
    "Cut": ("signs", "budget", "limit"),
    "Margin": ("weight", "entry", "cell", "both", "retain"),
    "Blend": ("cost", "identity", "mixture", "first", "price"),
    "Fresh": ("apply", "wash", "comm", "less", "fair"),
    "Charge": ("dominate", "paid", "upper"),
    "Compare": ("first", "both"),
    "Probe": ("receipt",),
    "Positive": ("step",),
    "Smooth": ("cost", "pass"),
    "Uniform": ("ranges", "one"),
    "Lifetime": ("order",),
}

CARDS = {
    "Mask": ("entry", "blank", "toggle"),
    "Alphabet": ("back", "channel"),
    "Shortage": ("transport", "exact_cost", "compare"),
    "Watch": ("read",),
    "Words": ("event",),
    "Rivals": ("from_zeros", "fair_read", "rare"),
    "Leak": ("zero", "fair_mask", "fails"),
    "Record": ("word", "record", "unchanged", "contrast"),
}


REFLECTIONS = {
    "Axes": ("basis", "keep", "price"),
    "Reflect": ("carries", "exists_output"),
    "Series": ("one", "series"),
    "Fixed": ("pair", "support"),
    "Cost": ("holds", "shortage", "bound"),
    "Transfer": ("spill",),
}


CLOCKS = {
    "Alarm": ("clock", "bill", "risk"),
    "Schedule": ("same", "both"),
    "Clocks": ("limit", "common"),
}


CONSTRUCTION = ("Spill", "PairTest", "Majority", "Vote", "Bank", "Move",
                "Store", "Round", "Guarantee", "Attain")


ESTIMATE = ("Bend", "Arc", "Shape", "Edge", "Site")
SITE = (*ESTIMATE, "Linked")
MIRROR = (*ESTIMATE, "Secant", "Squeeze", "Tilt", "Dial", "Events", "TwoBudgets",
          "Compare", "Probe", "Positive", "Smooth", "Uniform")


RETAINED = (*ESTIMATE, "Spill", "PairTest", "Labels", "Events", "TwoBudgets", "Joined",
            "Parallel", "Cut", "Margin", "Blend", "Fresh", "Charge")


# Put each common dependency through the checker once, in dependency order.
BRIDGE = (*dict.fromkeys((*MIRROR, *RETAINED, "Majority", "Vote", "Bank")), *REFLECTIONS, *CARDS)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--construction", action="store_true",
                        help="Check only the sealed majority construction and its dependencies")
    mode.add_argument("--retained", action="store_true",
                      help="Check the retained parts, entropy price and conditional ceiling")
    mode.add_argument("--site", action="store_true",
                      help="Check the single-site estimate and its applications to 91b and 92c")
    mode.add_argument("--mirror", action="store_true",
                      help="Check the dimension-independent reverse comparison")
    mode.add_argument("--cards", action="store_true",
                      help="Rebuild the shared comparison, word experiment and leaked-record test")
    mode.add_argument("--bridge", action="store_true",
                      help="Check arbitrary mirrors, including both word and quantum consequences")
    mode.add_argument("--synthesis", action="store_true",
                      help="Rebuild both applications and the joint schedule in a single clean run")
    mode.add_argument("--returns", action="store_true",
                      help="Rebuild the sealed bounds and transfer them to six states and every pure input")
    args = parser.parse_args()
    returns = {"ReturnTest": ("blocks", "send", "guarantee", "total", "average", "same",
                              "mean", "lifetime")}
    modules = ((*THEOREMS, *returns) if args.returns
               else (*THEOREMS, *CARDS, *CLOCKS) if args.synthesis
               else BRIDGE if args.bridge
               else (*MIRROR, "Majority", "Vote", "Bank", *CARDS) if args.cards
               else SITE if args.site else MIRROR if args.mirror
               else CONSTRUCTION if args.construction
               else RETAINED if args.retained else THEOREMS)
    checks = THEOREMS | CARDS | REFLECTIONS | CLOCKS | returns
    with TemporaryDirectory(prefix="phase-proof-") as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        for module in modules:
            names = checks[module]
            result = subprocess.run(
                ["lake", "env", "lean", "--root", str(HERE),
                 "-o", str(Path(tmp) / f"{module}.olean"), str(HERE / f"{module}.lean")],
                cwd=LEAN, env=env, stdout=subprocess.PIPE, text=True,
            )
            expected = [f"'{module}.{name}' depends on axioms: "
                        "[propext, Classical.choice, Quot.sound]" for name in names]
            if result.returncode or result.stdout.splitlines() != expected:
                raise RuntimeError(f"Unexpected proof report for {module}:\n" + result.stdout)
            print(f"{module} checked {', '.join(names)}.", flush=True)
    if "Lifetime" in modules:
        print("Both inequalities checked in the sealed protocol. Priority requires separate evidence.")


if __name__ == "__main__":
    main()
