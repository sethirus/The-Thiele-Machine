"""Recompile the general theorem and its Thiele consequence from source."""
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
KERNEL = ROOT / "coq/kernel"
LEAN = ROOT / "monograph/checks/lean"
DEPS = (
    "nfi/UniversalCertificationCost", "nfi/CommitmentVsErasure",
    "nfi/PermanentCertification", "foundation/AxCore",
    "foundation/AxMerge", "foundation/AxThiele",
)


def check(tmp):
    kernel = tmp / "kernel"
    kernel.mkdir()
    coqc = ["coqc", "-q", "-R", "kernel", "Kernel"]
    for module in DEPS:
        src = KERNEL / (module + ".v")
        shutil.copy(src, kernel)
        subprocess.run([*coqc, f"kernel/{src.name}"], cwd=tmp, check=True,
                       stdout=subprocess.DEVNULL)
    shutil.copy(HERE / "ButtonLaw.v", tmp)
    report = subprocess.check_output([*coqc, "ButtonLaw.v"], cwd=tmp, text=True)
    if report.splitlines() != ["Closed under the global context"] * 3:
        raise RuntimeError(report)
    subprocess.run(["coqchk", "-silent", "-R", "kernel", "Kernel", "ButtonLaw"],
                   cwd=tmp, check=True)
    print("Coq and coqchk passed. All three results closed.", flush=True)
    result = subprocess.run(
        ["lake", "env", "lean", "--root", str(HERE), "-o", str(tmp / "OutsideRoom.olean"),
         str(HERE / "OutsideRoom.lean")],
        cwd=LEAN, env=dict(os.environ, LEAN_PATH=str(tmp)), stdout=subprocess.PIPE, text=True,
    )
    expected = [
        f"'OutsideRoom.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        for name in ("lower", "button", "exact_room", "deskCounts")
    ]
    if result.returncode or result.stdout.splitlines() != expected:
        raise RuntimeError(result.stdout)
    print(result.stdout, end="")


if __name__ == "__main__":
    with TemporaryDirectory(prefix="button-room-") as directory:
        check(Path(directory))
