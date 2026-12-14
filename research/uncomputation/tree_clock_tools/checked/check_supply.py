"""Verify changes of supply and coverage of both arms of the visit search."""
from pathlib import Path
from shutil import copyfile
from subprocess import PIPE, run
from tempfile import TemporaryDirectory


def main():
    with TemporaryDirectory(prefix="tree-supply-") as work:
        for name, count in (("Weave", 2), ("Supply", 3)):
            src = Path(__file__).with_name(name + ".v")
            copyfile(src, Path(work) / src.name)
            result = run(["coqc", "-q", "-noglob", src.name], cwd=work,
                         check=True, text=True, stdout=PIPE)
            if result.stdout.splitlines() != ["Closed under the global context"] * count:
                raise RuntimeError(f"Unexpected assumptions in {src.name}\n{result.stdout}")
        run(["coqchk", "-silent", "-bytecode-compiler", "yes", "Weave", "Supply"],
            cwd=work, check=True)
    print("Checked the change of supply and the two choices, without numerical floors.")


if __name__ == "__main__":
    main()
