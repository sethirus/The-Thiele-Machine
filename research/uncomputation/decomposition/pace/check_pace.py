"""Replay the strip proofs from source, including both underlying price laws."""
from pathlib import Path
import subprocess
import tempfile


def replay():
    here = Path(__file__).resolve().parent
    root = here.parents[3]
    modules = (
        (root / "coq/kernel/nfi/UniversalCertificationCost.v", 1),
        (root / "monograph/checks/ch22_toll.v", 152),
        (here.parent / "ch22_settle.v", 24),
        (here / "ChainPace.v", 6),
        (here / "Deadline.v", 3),
        (here / "Inside.v", 4),
    )
    with tempfile.TemporaryDirectory(prefix="pace-") as folder:
        for path, count in modules:
            (Path(folder) / path.name).write_bytes(path.read_bytes())
            run = subprocess.run(["coqc", "-q", path.name], cwd=folder, check=True,
                                 stdout=subprocess.PIPE, text=True)
            if run.stdout.splitlines() != ["Closed under the global context"] * count:
                raise ValueError(f"Unexpected assumptions reported by {path.name}")
        subprocess.run(["coqchk", "-silent", *(f.stem for f, _ in modules)],
                       cwd=folder, check=True)


if __name__ == "__main__":
    replay()
