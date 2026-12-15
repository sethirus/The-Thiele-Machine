"""Recompile the fixed-list merge and comparison, then check the kernel terms."""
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
    modules = {"Weave": 3, "Hills": 1, "Match": 4}
    with TemporaryDirectory(prefix="tree-merge-") as work:
        build_meter(work)
        for name, count in modules.items():
            source = name + ".v"
            copyfile(HERE / source, Path(work) / source)
            result = run(["coqc", "-q", "-noglob", source], cwd=work,
                         check=True, text=True, stdout=PIPE)
            if result.stdout.splitlines() != ["Closed under the global context"] * count:
                raise RuntimeError(f"Unexpected assumptions in {name}\n{result.stdout}")
        run(["coqchk", "-silent", "-bytecode-compiler", "yes", *modules],
            cwd=work, check=True)
    print("Checked the exact reports, matching and replacement for two fixed lists.")


if __name__ == "__main__":
    main()
