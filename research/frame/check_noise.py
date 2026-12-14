"""Replay the matrix and channel proofs for row 91o."""
from pathlib import Path
import os
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / "monograph/checks/lean"
REPORTS = {
    "Crossing": ("score_formula", "continuous_score", "through_zero", "square",
                 "ordered", "pair", "sum_pairs", "slope", "backwards"),
    "ForwardDial": ("Crossing.both", "pair", "total", "forwards"),
    "MixedPort": ("probability", "lamp", "split", "rearrange", "column", "bound",
                  "attain", "sharp", "reading"),
    "TwoDials": ("endpoint", "pair"),
    "WireBend": ("gap_deriv", "slope_deriv", "binary"),
    "InverseGain": ("trial", "optimum", "order", "bend", "limit"),
    "ShiftedGain": ("formula", "symmetric", "lower", "unique", "onto", "inc", "mix",
                    "square", "solution", "comparison", "shifted"),
    "LogGain": ("log_integral", "change", "integrable", "integrate", "expand"),
    "AxesGain": ("preserve", "transport", "positive", "entry", "mass", "spectrum", "evaluate"),
    "MatrixLogGain": ("integrable", "eigenvalues", "common", "pointwise", "comparison"),
    "HessianGain": ("entries", "continuous", "formula", "comparison"),
    "TaylorGain": ("cont", "scalar"),
    "CrossGain": ("iso", "delta", "trace_formula"),
    "CornerGain": ("pd", "order", "pairing", "equation"),
    "BridgeGain": ("entry", "logarithm", "entries", "bridge"),
    "TraceGain": ("comparison", "increases", "concave"),
    "SignGain": ("commutes", "slope_zero", "increasing", "concavity"),
    "TransportGain": ("intertwine", "positive", "same"),
    "PinchGain": ("move", "fixed", "full", "average"),
    "PinchOrder": ("midpoint", "step", "remove", "pinching"),
    "SliceGain": ("orth", "pd", "split", "isolate", "parts", "reduction"),
    "ScaleGain": ("scalar", "undo", "scale_fn", "scale", "square", "corner", "normalized"),
    "BlockGain": ("diagonal", "compress", "average_signs", "normalize", "arbitrary",
                  "induction_step"),
    "TileGain": ("value", "monotonicity", "concavity"),
    "WeightedGain": ("scaled", "fallback", "combine"),
    "MeanGain": ("diagonal_size", "positive_sum", "comparison"),
    "JoinedGain": ("transfer", "bound"),
    "CornerAxes": ("same_norm", "represent", "match_range", "choose_axes", "norm_sq"),
    "FreeCorner": ("sides", "corners", "bound"),
    "ContinuousGain": ("cont", "agrees", "singular_values"),
    "ClosedGain": ("size_sq", "joint", "strict", "bound"),
    "TraceTotal": ("rotate", "read_total", "split", "two"),
    "BlockEntropy": ("mass", "little", "sides", "inequality"),
    "BlockEnergy": ("cauchy", "blocks", "average", "one", "inequality"),
    "BlockStep": ("blocks", "lift_star", "step"),
    "WireScalar": ("scale", "ordered", "two"),
    "WireBase": ("commute", "diagonal", "positive"),
    "TwoCopies": ("weighted", "compare", "copied", "arbitrary"),
    "PauliBuilt": ("phase", "single", "inherited", "appended", "extend", "adjoint"),
    "AllWires": ("start", "next", "dimension", "entropy"),
    "TraceWeights": ("square", "entries", "change"),
    "WireWeights": ("skew", "start", "extra", "carry", "full", "weights", "normalized"),
    "DialWeights": ("half", "read", "common", "channel"),
    "TraceSecant": ("step", "row", "limit", "secant"),
    "TracePath": ("entry", "trace"),
    "PowerShift": ("product", "shift", "moving"),
    "DialPath": ("atPower", "rate", "fixed", "moving"),
    "SortedTrace": ("lower", "follow", "order", "continuous"),
    "WirePath": ("snapshot", "point", "fromData", "run", "speed", "wires"),
    "WashSite": ("linear", "symmetric", "coin", "strict", "twice"),
    "BlockSite": ("first", "extra", "copies", "inheritSite", "independent"),
    "WashProduct": ("laws", "strict", "init", "compose", "symmetric"),
    "WireNoise": ("inheritProduct", "addWire", "actual"),
    "WashClock": ("combine", "equation", "path"),
    "WireBounds": ("geometric", "mean", "endpoint", "both", "forward", "reverse"),
    "TestAxes": ("rows", "cols", "read", "pairBound"),
    "PowerOrder": ("ordered", "adjust"),
    "TestPair": ("strict",),
    "WashLimits": ("positive", "site", "layer", "pairing"),
    "WireGauge": ("axesOf", "read", "nonnegative", "agrees", "two", "continuous"),
    "ClosedWash": ("forward", "pairBound"),
    "SignedWash": ("nonnegative", "difference", "parts", "forward"),
}


def verify(module, report):
    names = [name if "." in name else f"{module}.{name}" for name in REPORTS[module]]
    if report.splitlines() != [
        f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" for name in names
    ]:
        raise ValueError(f"Unexpected noise reports for {module}:\n{report}")


def main():
    with tempfile.TemporaryDirectory(prefix="noisy-dial-") as tmp:
        for module, names in REPORTS.items():
            result = subprocess.run(
                ["lake", "env", "lean", "--root", str(HERE),
                 "-o", str(Path(tmp) / f"{module}.olean"), str(HERE / f"{module}.lean")],
                cwd=LEAN, env=dict(os.environ, LEAN_PATH=tmp), text=True, stdout=subprocess.PIPE,
            )
            if result.returncode:
                raise RuntimeError(result.stdout)
            verify(module, result.stdout)
            print(module, "checked", len(names), "reports.", flush=True)


if __name__ == "__main__":
    main()
