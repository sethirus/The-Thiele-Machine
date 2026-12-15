"""Rebuild the replacement argument for report tables from source and recheck them in the kernel."""
from pathlib import Path
from shutil import copyfile
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

if __package__:
    from .certification import build_meter
else:
    from certification import build_meter

HERE = Path(__file__).resolve().parent


def main():
    counts = {
        "Weave": 3, "Hills": 1, "Match": 4, "Finish": 5, "Prune": 4,
    }
    with TemporaryDirectory(prefix="tree-prune-") as tmp:
        build_meter(tmp)
        for name, expected in counts.items():
            src = HERE / (name + ".v")
            copyfile(src, Path(tmp) / src.name)
            print("Checking", name, flush=True)
            result = run(["coqc", "-q", "-noglob", src.name], cwd=tmp,
                         check=True, text=True, stdout=PIPE)
            if result.stdout.splitlines() != ["Closed under the global context"] * expected:
                raise RuntimeError(f"Unexpected assumptions in {src.name}\n{result.stdout}")
        run(["coqchk", "-silent", "-bytecode-compiler", "yes", "Prune"],
            cwd=tmp, check=True)
    print("Checked pruning under the two comparison conditions at every height.")


if __name__ == "__main__":
    main()
