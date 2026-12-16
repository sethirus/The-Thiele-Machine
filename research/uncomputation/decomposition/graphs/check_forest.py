"""Check all four exact tree clocks and least-stock proofs from source."""
from pathlib import Path
import subprocess
import tempfile


def replay():
    with tempfile.TemporaryDirectory(prefix="forest-proof-") as temp:
        kernel = Path(__file__).resolve().parents[4] / "coq/kernel/nfi/UniversalCertificationCost.v"
        (Path(temp) / kernel.name).write_bytes(kernel.read_bytes())
        subprocess.run(["coqc", "-q", kernel.name], cwd=temp, check=True, stdout=subprocess.PIPE)
        for name, count in [("Sink.v", 9), ("Forest.v", 7), ("Forks.v", 6), ("Four.v", 6)]:
            (Path(temp) / name).write_bytes(Path(__file__).with_name(name).read_bytes())
            out = subprocess.run(["coqc", "-q", name], cwd=temp, check=True,
                                 text=True, stdout=subprocess.PIPE).stdout
            if out.splitlines() != ["Closed under the global context"] * count:
                raise ValueError(f"Unexpected assumptions in {name}")
        subprocess.run(["coqchk", "-silent", "-bytecode-compiler", "yes", "Four"], cwd=temp, check=True)


if __name__ == "__main__":
    replay()
    print("TREE-GENERAL")
