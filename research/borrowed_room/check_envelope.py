"""Replay the borrowed-word proofs from source in both kernels."""
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / "monograph/checks/lean"
REPORTS = ("effect", "opposite", "joint_score", "encode", "average", "time_share")


def check_lean(output):
    expected = [f"'Envelope.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for name in REPORTS]
    if output.splitlines() != expected:
        raise ValueError(f"Unexpected quantum proof assumptions or warnings\n{output}")


def replay():
    with tempfile.TemporaryDirectory(prefix="borrowed-word-") as tmp:
        room = Path(tmp)
        kernel = HERE.parents[1] / "coq/kernel/nfi/UniversalCertificationCost.v"
        (room / kernel.name).write_bytes(kernel.read_bytes())
        subprocess.run(["coqc", "-q", kernel.name], cwd=room, check=True, stdout=subprocess.PIPE)
        (room / "Envelope.v").write_bytes((HERE / "Envelope.v").read_bytes())
        reports = subprocess.check_output(["coqc", "-q", "Envelope.v"], cwd=room, text=True)
        if reports.splitlines() != ["Closed under the global context"] * 5:
            raise ValueError(f"Unexpected classical proof assumptions\n{reports}")
        subprocess.run(["coqchk", "-silent", "Envelope"], cwd=room, check=True)
        observed = subprocess.check_output([sys.executable, str(HERE / "check.py")],
                                           cwd=room, text=True)
        expected = ["65536 encoders checked",
                    *(f"{e}/8 return errors: {12+e}/16 correct coin answers" for e in range(5))]
        if observed.splitlines() != expected:
            raise ValueError(f"Classical endpoint mismatch\n{observed}")
        source = room / "Envelope.lean"
        source.write_bytes((HERE / source.name).read_bytes())
        subprocess.run(["lake", "build", "Mathlib.Analysis.Matrix.Order", "Mathlib.Tactic.Ring",
                        "Mathlib.Tactic.Linarith"], cwd=LEAN, check=True, stdout=subprocess.DEVNULL)
        checked = subprocess.run(["lake", "env", "lean", "--root", str(room), str(source)],
                                 cwd=LEAN, stdout=subprocess.PIPE, text=True)
        if checked.returncode:
            raise RuntimeError(checked.stdout)
        check_lean(checked.stdout)


if __name__ == "__main__":
    replay()
    print("BORROW")
