"""Build the same certification kernel for each isolated tree replay."""
from pathlib import Path
from shutil import copyfile
from subprocess import check_output


def build_meter(directory):
    root = Path(__file__).resolve().parents[4]
    source = root / "coq/kernel/nfi/UniversalCertificationCost.v"
    copyfile(source, Path(directory) / source.name)
    result = check_output(["coqc", "-q", "-noglob", source.name], cwd=directory, text=True)
    if result.splitlines() != ["Closed under the global context"]:
        raise RuntimeError(f"Unexpected assumptions in {source.name}\n{result}")
