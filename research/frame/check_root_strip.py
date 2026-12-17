"""Recompile the strip game as a Thiele machine against the book's game files."""
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from research.frame import check_root

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
GAME = (
    ROOT / "coq/kernel/nfi/UniversalCertificationCost.v",
    ROOT / "monograph/checks/ch22_toll.v",
    ROOT / "research/uncomputation/decomposition/ch22_settle.v",
)
RESULTS = (
    "strip_member", "plays_are_runs", "runs_are_plays", "settling_costs",
    "strip_ceiling", "strip_attained", "reach_ceiling", "reach_attained",
    "commit_merges_by_the_root", "wipe_merges", "free_keeps_apart",
    "every_kept_reading_is_paid", "once_kept",
)
KEY = "RootStrip: %d results closed under the global context; coqchk passed."
QUIET = ["-w", "-masking-absolute-name"]


def prepare(tmp):
    """Compile the kernel, the root and the game files.  The game takes minutes."""
    coqc = check_root.prepare(tmp)
    code, report = check_root.compile_root(tmp, coqc, (HERE / "Root.v").read_text())
    if code:
        raise RuntimeError(report)
    for src in GAME:
        shutil.copy(src, tmp)
        subprocess.run(["coqc", "-q", src.name], cwd=tmp, check=True,
                       stdout=subprocess.DEVNULL)
    return [*coqc, *QUIET]


def compile_strip(tmp, coqc, text):
    (tmp / "RootStrip.v").write_text(text)
    done = subprocess.run([*coqc, "RootStrip.v"], cwd=tmp, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return done.returncode, done.stdout


def check(tmp):
    source = (HERE / "RootStrip.v").read_text()
    asked = [line.split()[2].rstrip(".") for line in source.splitlines()
             if line.startswith("Print Assumptions ")]
    if tuple(asked) != RESULTS:
        raise RuntimeError(f"results asked about: {asked}")
    for word in ("Axiom", "Admitted", "Parameter", "Hypothesis"):
        if word in source:
            raise RuntimeError("the source declares an assumption")
    coqc = prepare(tmp)
    code, report = compile_strip(tmp, coqc, source)
    if code or report.splitlines() != ["Closed under the global context"] * len(RESULTS):
        raise RuntimeError(report)
    subprocess.run(["coqchk", "-silent", "-R", "kernel", "Kernel", "RootStrip"],
                   cwd=tmp, check=True)
    print(KEY % len(RESULTS), flush=True)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="root-strip-") as directory:
        check(Path(directory))
    sys.exit(0)
