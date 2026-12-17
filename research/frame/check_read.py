"""Replay the block ceiling on actual histories. Does not certify the other READ obligations."""
from pathlib import Path
import os
import subprocess
import sys
import tempfile

if __package__:
    from . import check_noise, check_reservoir, check_signal
else:
    import check_noise
    import check_reservoir
    import check_signal

BASE = ("BackwardsRead", "AgeRead", "AgeRate", "AgeFlips", "AgeShift", "AgeVotes",
        "AgeDepth", "AgeSeries", "BlockRate", "SignedReserve", "AgeHistory")
AGE = {
    "ReadPower": ("table", "spectral", "nonneg", "rotate", "weather"),
    "ReadDiagonal": ("concave", "diag", "spread"),
    "ReadTensor": ("axesProduct", "tensor", "discard"),
    "ReadDiscard": ("average", "discard", "replace"),
    "ReadAllowance": ("gaugePos", "more", "reindex", "move", "total"),
    "ReadPrice": ("discount", "agrees", "price", "wires"),
    "ReadPair": ("rangePower", "advance", "reading"),
    "ReadLoss": ("scaleGauge", "loss", "error"),
    "ReadBlock": ("channel", "factor", "loss"),
    "ReadStretch": ("initial", "nextState", "split", "every", "earlier"),
    "ReadWindow": ("segment", "total"),
    "ReadDepth": ("sum", "trialBound", "uniformBound"),
    "ReadStates": ("morning", "uniform"),
    "ReadExample": ("four", "wires", "discounted"),
    "ReadDigits": ("digits", "root", "small"),
    "ReadCoins": ("moment", "cost", "morning"),
    "ReadBiased": ("four", "bound"),
    "SignDiagonal": ("table", "spread", "basis"),
    "SignCancel": ("positive",),
    "SignBoth": ("one", "both"),
    "SignEight": ("input", "difference", "fails"),
}
SIGNS = {
    "SignSlope": ("scalar", "moment", "unit", "tangent", "left"),
    "SignContract": ("delivery", "wash"),
    "SignMoment": ("jensen", "lower", "test"),
    "SignRecovery": ("scale", "unit", "recover"),
    "SignError": ("sub", "effect", "loss"),
    "SignPort": ("actualPort", "nonneg", "recordNonneg", "send"),
    "SignDay": ("advance",),
    "SignChain": ("chain",),
    "SignRun": ("finite",),
    "SignEcho": ("bound", "cap", "initial"),
    "SignHistory": ("backwards", "run"),
    "SignRate": ("nonnegative", "select", "trial"),
    "SignUniform": ("uniform",),
    "SignExample": ("charge46", "ceiling"),
}
# Audit the new comparison without issuing a completion receipt for either draft.
COLLECTIVE = {
    "CollectiveRate": ("above", "meet", "unrollFinite", "unroll", "next", "tangent", "exponent"),
    "CollectiveDepth": ("ceiling", "exactRate", "fixedPort", "ofEstimate"),
    "CollectiveSign": ("sign",),
    "CollectiveWash": ("unit", "moment"),
    "CollectivePort": ("back", "permutation"),
    "CollectiveTilt": ("tilt",),
    "CollectiveWindow": ("condition", "crossing"),
    "CollectiveReadout": ("count", "read", "distinguish"),
    "CollectiveScale": ("negligible", "decay"),
    "CollectiveFinite": ("lower", "rateOfTraces"),
    "CollectiveLayer": ("mode", "layer", "entropy"),
    "CollectiveRank": ("tail", "compare"),
    "CollectiveGain": ("scale", "square"),
    "Majority": ("base_range", "blocks", "pairing", "paired", "notes", "mass", "tail"),
    "CollectiveLists": ("place", "order", "unique", "half", "paired", "margin", "size",
                        "leading", "prepares"),
    "CollectiveHistory": ("exactRate",),
    "CollectiveOptimum": ("suffix", "actualPair", "allowance", "finite", "least",
                          "bounded", "atOptimum", "attained", "realized", "sandwich",
                          "width", "fromTrials", "both"),
    "CollectiveWires": ("zeros", "legal", "wiring", "build", "normalize", "output", "physical"),
    "CollectiveDiagonal": ("base", "old", "add", "head", "diagonal", "valid", "bitProb",
                            "transport", "wash", "delivery", "tick"),
    "CollectiveStation": ("fixed", "mirror", "turn", "same", "factor", "marginal", "advance",
                           "test", "prob", "stationary"),
    "CollectivePaths": ("first", "more", "slice", "nonnegative", "sign", "parity", "pole",
                         "nextWord", "joint"),
    "CollectiveTrial": ("variation", "observe", "wins", "trial", "rates"),
}
# The weak-noise result uses both device rates, never conversely.
LIMITS = {
    "ReadSixtyFour": ("transfer", "device", "biased"),
    "FiveWires": ("tolerance", "limit", "histories", "device"),
    "WeakRate": ("bounds", "weak"),
    "EchoLimits": ("both", "strict", "unbounded"),
}
READ = {**AGE, **SIGNS, **COLLECTIVE, **LIMITS}
DEPENDENCIES = (*check_noise.REPORTS, *check_signal.BASE, *check_signal.SIGNAL)
AGE_MODULES = (*DEPENDENCIES, *BASE, *AGE)
MODULES = (*AGE_MODULES, *SIGNS, *COLLECTIVE)


def report(module, name):
    if (module, name) == ("CollectiveOptimum", "width"):
        return "'CollectiveOptimum.width' depends on axioms: [propext, Quot.sound]"
    if (module, name) == ("CollectivePort", "back"):
        return "'CollectivePort.back' depends on axioms: [propext]"
    if (module, name) == ("ReadDigits", "digits"):
        return "'ReadDigits.digits' depends on axioms: [propext]"
    return check_reservoir.report(module, name)


def verify(module, output):
    if module in DEPENDENCIES:
        return check_signal.verify(module, output)
    names = check_reservoir.PROOFS[module] if module in BASE else READ[module]
    if output.splitlines() != [report(module, name) for name in names]:
        raise ValueError(f"Unexpected proof report for {module}:\n{output}")


def main():
    modules = (*MODULES, *LIMITS)
    if len(set(modules)) != len(modules):
        raise ValueError("Duplicate module in combined replay")
    with tempfile.TemporaryDirectory(prefix="read-") as tmp:
        for module in modules:
            result = subprocess.run(
                ["lake", "env", "lean", "--root", str(check_noise.HERE),
                 "-o", str(Path(tmp) / f"{module}.olean"), str(check_noise.HERE / f"{module}.lean")],
                cwd=check_noise.LEAN, env=dict(os.environ, LEAN_PATH=tmp),
                stdout=subprocess.PIPE, text=True,
            )
            if result.returncode:
                raise RuntimeError(result.stdout)
            verify(module, result.stdout)
            print(module, "checked", flush=True)
    subprocess.run([sys.executable, "-m", "pytest", "-q", "--strict-backends",
                    "--require-passes", "tests/test_book_ledger.py",
                    "tests/test_reservoir_noise.py", "tests/test_reservoir_limit.py",
                    "tests/test_read_blocks.py", "tests/test_mixed_delivery.py",
                    "tests/test_collective_rate.py"],
                   cwd=check_noise.HERE.parents[1], check=True)
    root = check_noise.HERE.parents[1]
    subprocess.run([sys.executable, "research/frame/check_weak_rate.py"], cwd=root, check=True)
    subprocess.run([sys.executable, "-m", "pytest", "-q", "--strict-backends",
                    "--require-passes", "tests/test_weak_rate.py"], cwd=root, check=True)
    print("RATE-LIMIT")
    print("ECHO-FIVE")
    for key in ("L-91o", "RESERVOIR-LIMIT", "L-91p", "L-91q", "L-91r", "L-91s", "L-91t"):
        print(key)


if __name__ == "__main__":
    main()
