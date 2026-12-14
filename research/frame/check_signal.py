"""Replay the actual noisy layers and the two-budget signal bound together."""
from pathlib import Path
import os
import subprocess
import sys
import tempfile

if __package__:
    from . import check_noise, check_reservoir
else:
    import check_noise
    import check_reservoir

BASE = ("TwoBudgets", "ReservoirLimit", "PortMoment", "Ages", "AgeRisk", "AgeNoise",
        "AgeChannel", "AgeEcho", "AgeState", "PortPower", "PortHistory", "SuffixRate")
SIGNAL = {
    "SignalSize": ("scalar", "absolute", "energy", "first"),
    "SignalSigns": ("fixed", "unital", "same", "signs"),
    "SignalTest": ("positive", "choose", "half", "error"),
    "SignalLoss": ("loss", "normalize", "actualError"),
    "SignalStep": ("scalar", "second", "both"),
    "SignalRun": ("contract", "live", "bound"),
    "SignalDelivery": ("difference", "contract", "start"),
    "SignalPort": ("reindexAvg", "reindexSize", "discardPos", "reset", "move"),
    "SignalChain": ("make", "ceiling"),
    "SignalEcho": ("unit", "start", "size", "smooth"),
    "SignalWindow": ("last", "cap", "ceiling"),
    "SignalDepth": ("uneven", "trial", "uniform"),
    "SignalStates": ("increase", "scales", "earlier", "actualPair"),
    "SignalExample": ("bill", "depth64", "comparison", "earlier"),
}


def verify(module, output):
    if module in check_noise.REPORTS:
        return check_noise.verify(module, output)
    names = check_reservoir.PROOFS[module] if module in BASE else SIGNAL[module]
    if output.splitlines() != [check_reservoir.report(module, name) for name in names]:
        raise ValueError(f"Unexpected proof report for {module}:\n{output}")


def main():
    modules = [*check_noise.REPORTS, *BASE, *SIGNAL]
    if len(set(modules)) != len(modules):
        raise ValueError("Duplicate module in combined replay")
    with tempfile.TemporaryDirectory(prefix="signal-") as tmp:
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
                    "tests/test_reservoir_noise.py", "tests/test_reservoir_limit.py"],
                   cwd=check_noise.HERE.parents[1], check=True)
    for key in ("L-91o", "RESERVOIR-LIMIT", "L-91p"):
        print(key)


if __name__ == "__main__":
    main()
