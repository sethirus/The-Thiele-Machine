"""Rebuild the executable compact tables from source and recheck them in the kernel."""
from pathlib import Path
from shutil import copyfile
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def main():
    counts = {
        "Weave": 2, "Hills": 1, "Match": 4, "Finish": 5, "Prune": 4,
        "Corners": 4, "Packed": 2, "Totals": 7,
    }
    with TemporaryDirectory(prefix="tree-corners-") as tmp:
        for name, expected in counts.items():
            src = HERE / (name + ".v")
            copyfile(src, Path(tmp) / src.name)
            print("Checking", name, flush=True)
            result = run(["coqc", "-q", "-noglob", src.name], cwd=tmp,
                         check=True, text=True, stdout=PIPE)
            if result.stdout.splitlines() != ["Closed under the global context"] * expected:
                raise RuntimeError(f"Unexpected assumptions in {src.name}\n{result.stdout}")
        run(["coqchk", "-silent", "-bytecode-compiler", "yes", "Totals"],
            cwd=tmp, check=True)
    print("Checked the finite representation and symbolic thresholds through height seven.")


if __name__ == "__main__":
    main()
