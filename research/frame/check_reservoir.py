"""Check finite-age voting from quantum starts and the scalar upper estimates."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / "monograph/checks/lean"
PROOFS = {
    "Ages": ("permutation", "first_error", "seven_billion", "thirteen_million",
             "all_rows", "blocks"),
    "AgeRisk": ("pair", "cancel", "mean", "mask_total", "one", "two",
                "mass", "inverse", "new_mean", "old_mean"),
    "AgeRead": ("wrong", "normalized", "nonneg", "start_mean", "later_mean",
                "path", "bound", "separate"),
    "AgeRate": ("positive", "power", "faster", "suffix"),
    "AgeWires": ("constant", "rule", "reversible", "rows", "trace", "observe", "distinguish"),
    "AgeFlips": ("separate", "digit_mean", "life_mass", "cost"),
    "AgeShift": ("reversible", "agree", "first_bad"),
    "AgeVotes": ("normalized", "births", "mean_cost", "wrong", "bound", "distance"),
    "AgeSlots": ("address", "distinct", "hit", "product"),
    "AgeDepth": ("room", "rate_pos", "ticks", "achievable"),
    "AgeSeries": ("summable", "improves", "compare", "finite_rate", "limit", "achieve"),
    "AgeRule": ("likelihood", "wires", "average", "mixtures"),
    "AgeTable": ("sums", "first_gap", "law"),
    "AgeGap": ("legal", "observable", "long_read", "check", "start", "tick",
               "iterate_gap", "block_bound", "thirty_two_billion"),
    "OneRow": ("probabilities", "range", "contraction", "event", "powers",
               "blocks", "thirteen", "upper"),
    "TwoBudgets": ("tilt", "mirror", "accumulate", "spill", "logarithmic", "upper"),
    "BackwardsRead": ("add", "blocks", "weights", "finite"),
    "BlockRate": ("select", "uniform", "counted"),
    "ReservoirLimit": ("charge", "ceiling", "admissible", "sharper", "continuous", "finite"),
    "SuffixRate": ("successor", "choose", "uniform"),
    "SignedReserve": ("split", "normalize", "cancel", "correction", "uniform", "slack", "pair", "limit", "sharper", "finite"),
    "AgeCoins": ("coefficients", "ends", "face_step", "compress"),
    "AgeKernel": ("young_counts", "step_reduce", "run_reduce", "long_read"),
    "OldWires": ("bounded", "weight", "push", "reduce", "upper"),
    "OldRate": ("normalized", "half", "centre", "middle"),
    "OldWidth": ("decay", "bound", "absorb", "ceiling"),
    "AgeCompare": ("event", "budget", "strict"),
    "AgeNoise": ("one", "diagonal", "unitary", "permute"),
    "AgeChannel": ("total", "common", "replace", "match_step", "run"),
    "AgeEcho": ("span", "expand", "mass", "leftover", "contract"),
    "AgeHistory": ("valid", "recent", "echo", "reservoir"),
    "AgeOff": ("cross", "weight", "diag_zero", "bound"),
    "AgeDecay": ("no_diagonal", "decay", "reindex", "discard", "tick_bound"),
    "AgeState": ("column", "entries"),
    "AgeStart": ("subtract", "follow", "distance", "reservoir"),
    "AgeTest": ("limits", "observable", "gap"),
    "AgeEnd": ("AgeTest.read_limit", "next", "after", "continuations"),
    "AgeLayout": ("count", "ports", "split", "mask", "ignore", "step"),
    "AgeStream": ("last", "distribution"),
    "AgeRing": ("weights", "live", "same", "whole"),
    "AgeBallot": ("legal", "suffix", "average", "exact_mean", "separate"),
    "AgeMemory": ("prepared", "from_past", "success", "rate"),
    "OldBin": ("digits", "mass", "counts", "total", "error"),
    "OldMajor": ("right", "wrong", "nearer", "decision", "misses"),
    "OldMix": ("forced", "keep", "output", "next"),
    "OldLast": ("reduce", "range", "final", "shrink"),
    "OldEnd": ("transfer", "between", "ceiling"),
    "AgeMatch": ("separation",),
    "ScoreFaces": ("length", "copies", "bit", "weighted", "pair", "refresh", "run", "long_read"),
    "OldFixed": ("exact_tail", "all_tests"),
    "AgeCases": ("fixed", "upper"),
    "ScoreGate": ("size", "split", "one", "step"),
    "ScoreRun": ("first", "next", "simulate"),
    "ScoreRead": ("legal", "prepared", "measured", "separation"),
    "PortPower": ("trace_power", "rotate", "purity", "tensor", "loss", "charge", "logarithmic"),
    "PortHistory": ("past", "forever", "pair", "bounds", "echo", "initial", "convert",
                    "delivery", "received", "suffix"),
    "PortMoment": ("mix", "smooth", "overlap", "forward", "reverse_size", "effect",
                   "error_floor"),
}


def report(module, name):
    full = f"'{name}'" if "." in name else f"'{module}.{name}'"
    axioms = "[propext, Classical.choice, Quot.sound]"
    if ((module == "ScoreFaces" and name in {"length", "copies"})
            or (module == "AgeTable" and name in {"sums", "first_gap"})
            or (module == "AgeCoins" and name in {"coefficients", "ends"})
            or (module == "OneRow" and name in {"probabilities", "powers"})):
        axioms = "[propext]"
    if ((module == "AgeVotes" and name == "births")
            or (module == "AgeSlots" and name in {"address", "distinct", "hit"})
            or (module == "AgeDepth" and name == "room")):
        axioms = "[propext, Quot.sound]"
    if module == "Ages":
        if name == "permutation":
            axioms = "[propext]"
        elif name == "first_error":
            axioms = "[propext, Quot.sound]"
        else:
            return full + " does not depend on any axioms"
    return full + " depends on axioms: " + axioms


def main():
    with TemporaryDirectory(prefix="reservoir-") as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        for module, names in PROOFS.items():
            result = subprocess.run(
                ["lake", "env", "lean", "--root", str(HERE),
                 "-o", str(Path(tmp) / f"{module}.olean"), str(HERE / f"{module}.lean")],
                cwd=LEAN, env=env, stdout=subprocess.PIPE, text=True,
            )
            if result.returncode or result.stdout.splitlines() != [report(module, n) for n in names]:
                raise RuntimeError(f"Unexpected proof report for {module}:\n" + result.stdout)
            print(f"{module} checked {', '.join(names)}.", flush=True)
    print("Checked voting rates, the finite comparison and scalar estimates. Optimality and priority remain open.")


if __name__ == "__main__":
    main()
