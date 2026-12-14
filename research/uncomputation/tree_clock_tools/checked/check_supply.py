"""Verify the supply changes, offer coverage and finite drawer checker."""
from pathlib import Path
from shutil import copyfile
from subprocess import PIPE, run
from tempfile import TemporaryDirectory


def main():
    with TemporaryDirectory(prefix="tree-supply-") as work:
        for name, count in (("Weave", 2), ("Supply", 3), ("Offers", 6), ("Drawer", 4)):
            src = Path(__file__).with_name(name + ".v")
            copyfile(src, Path(work) / src.name)
            result = run(["coqc", "-q", "-noglob", src.name], cwd=work,
                         check=True, text=True, stdout=PIPE)
            if result.stdout.splitlines() != ["Closed under the global context"] * count:
                raise RuntimeError(f"Unexpected assumptions in {src.name}\n{result.stdout}")
        run(["coqchk", "-silent", "-bytecode-compiler", "yes", "Weave", "Supply", "Offers", "Drawer"],
            cwd=work, check=True)
    print("Checked changes of supply, both choices and offer coverage. No height-six numerical floors.")


if __name__ == "__main__":
    main()
