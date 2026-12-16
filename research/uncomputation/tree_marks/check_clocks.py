"""Recompute every archived mark budget from the move rules, in tick order."""
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
# Last budget printed, beginning at stock h+2. Two runs end before both
# floors. Never extrapolate those rows to a larger budget.
LIMITS = {
    2: [2, 1, 1],
    3: [4, 4, 2, 2] + [1] * 6,
    4: [10, 7, 6, 4, 4] + [3] * 4 + [2] * 2 + [1] * 14,
    5: [18, 14, 11, 9, 8, 1],
    6: [33, 2],
}
CASES = {(h, s): e for h, budgets in LIMITS.items()
         for s, e in enumerate(budgets, h + 2)}


def archived(h, s):
    return HERE / "out4" / f"h{h}_S{s}.txt"


def compare(exe, h, s, budget):
    run = subprocess.run([exe, str(h), str(s), str(budget)],
                         check=True, stdout=subprocess.PIPE)
    if run.stdout != archived(h, s).read_bytes():
        raise ValueError(f"Move counts or reached sets disagree at height {h}, stock {s}")


def compile_clocks(target):
    subprocess.run(["g++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror",
                    str(HERE / "clocks.cpp"), "-o", target], check=True)


def summaries():
    if set((HERE / "out4").glob("*.txt")) != {archived(*key) for key in CASES}:
        raise ValueError("Incomplete frontier inventory")
    for program, expected in [("frontier.py", "frontiers.txt"), ("psi.py", "psi_vs_exact.txt"),
                              ("h5large.py", "h5_large_S_certified.txt")]:
        printed = subprocess.check_output([sys.executable, "-B", program], cwd=HERE)
        if printed != (HERE / expected).read_bytes():
            raise ValueError(f"{expected} differs from the archived budgets")
    rows = subprocess.check_output([sys.executable, "-B", "testcrossed.py"], cwd=HERE)
    if rows != b"175 positive budgets agree\n":
        raise ValueError("Incomplete block comparison")


def returns(binary):
    paths = sorted((HERE / "outM").glob("*.txt"))
    if len(paths) != 232:
        raise ValueError("Incomplete return inventory")
    for path in paths:
        h, out, back, cut = map(int, path.stem.removeprefix("M_").split("_"))
        data = path.read_bytes()
        args = h, out, len(data.splitlines()) - 1, back, cut
        if subprocess.check_output([binary, *map(str, args)]) != data:
            raise ValueError(f"Return clocks disagree for {path.name}")


if __name__ == "__main__":
    summaries()
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / "clocks"
        compile_clocks(binary)
        for (h, s), e in CASES.items():
            print(f"Height {h}, stock {s}, budgets 0 to {e}", flush=True)
            compare(binary, h, s, e)
        returns(binary)
