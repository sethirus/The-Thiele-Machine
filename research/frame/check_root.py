"""Recompile the root theorems from source and confirm nothing is assumed."""
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
KERNEL = ROOT / "coq/kernel"
DEPS = (
    "nfi/UniversalCertificationCost", "nfi/CommitmentVsErasure",
    "nfi/PermanentCertification", "foundation/AxCore",
    "foundation/AxMerge", "foundation/AxThiele",
)
RESULTS = (
    "raise_merges", "whole_space", "no_return", "toll_on_the_merge",
    "no_finite_room", "machine_room", "room_for_turns", "root",
    "rises_counted", "rises_fit", "bill_covers",
)
KEY = "Root: %d results closed under the global context; coqchk passed."


def prepare(tmp):
    """Compile the kernel files the root rests on, and the desk law."""
    kernel = tmp / "kernel"
    kernel.mkdir()
    coqc = ["coqc", "-q", "-R", "kernel", "Kernel"]
    for module in DEPS:
        src = KERNEL / (module + ".v")
        shutil.copy(src, kernel)
        subprocess.run([*coqc, f"kernel/{src.name}"], cwd=tmp, check=True,
                       stdout=subprocess.DEVNULL)
    shutil.copy(HERE / "ButtonLaw.v", tmp)
    subprocess.run([*coqc, "ButtonLaw.v"], cwd=tmp, check=True,
                   stdout=subprocess.DEVNULL)
    return coqc


def compile_root(tmp, coqc, text):
    """Return coqc's exit code and printed report for the given source."""
    (tmp / "Root.v").write_text(text)
    done = subprocess.run([*coqc, "Root.v"], cwd=tmp, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return done.returncode, done.stdout


def check(tmp):
    source = (HERE / "Root.v").read_text()
    asked = [line.split()[2].rstrip(".") for line in source.splitlines()
             if line.startswith("Print Assumptions ")]
    if tuple(asked) != RESULTS:
        raise RuntimeError(f"results asked about: {asked}")
    if "Axiom" in source or "Admitted" in source or "Parameter" in source:
        raise RuntimeError("the source declares an assumption")
    coqc = prepare(tmp)
    code, report = compile_root(tmp, coqc, source)
    if code or report.splitlines() != ["Closed under the global context"] * len(RESULTS):
        raise RuntimeError(report)
    subprocess.run(["coqchk", "-silent", "-R", "kernel", "Kernel", "ButtonLaw", "Root"],
                   cwd=tmp, check=True)
    print(KEY % len(RESULTS), flush=True)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="root-") as directory:
        check(Path(directory))
    sys.exit(0)
