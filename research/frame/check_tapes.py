"""Build the two tape directions and the observation lemmas from source."""
from pathlib import Path
import subprocess
import tempfile

CORE = ("nfi/UniversalCertificationCost", "nfi/CommitmentVsErasure", "nfi/PermanentCertification",
        "foundation/AxCore", "foundation/AxMerge", "foundation/AxThiele", "foundation/ProperSubsumption",
        "nfi/ShadowLift", "nfi/ShadowTuring", "nfi/TuringComplete")
TABLES = ("WLang", "WLib", "WTuring", "UInterp", "Universal", "Converse", "Dialogue", "TableClerk")
DIALOGUE = "monograph/checks/ch23_what_a_run_computes.v"
VIEWS = "research/frame/TapeViews.v"


def replay(root: Path) -> None:
    with tempfile.TemporaryDirectory(prefix="tape-views-") as folder:
        tmp = Path(folder)
        (tmp / "kernel").mkdir()
        flags = ["-R", "kernel", "Kernel"]

        def compile_source(path, count=None):
            result = subprocess.run(["coqc", "-q", *flags, path], cwd=tmp, check=True,
                                    stdout=subprocess.PIPE, text=True)
            if count is not None and result.stdout.splitlines() != ["Closed under the global context"] * count:
                raise ValueError(f"Unexpected assumptions or missing result in {path}")

        for module in (*CORE, *("computability/" + name for name in TABLES)):
            source = root / "coq/kernel" / (module + ".v")
            (tmp / "kernel" / source.name).write_bytes(source.read_bytes())
            compile_source("kernel/" + source.name)
        for file, reports in [(DIALOGUE, 34), (VIEWS, 4)]:
            (tmp / Path(file).name).write_bytes((root / file).read_bytes())
            compile_source(Path(file).name, reports)

        rows = (root / "monograph/checks/proof_map.md").read_text().splitlines()
        claims = []
        for key in ("117j", "117k"):
            row, = (line for line in rows if line.startswith(f"| {key} |"))
            for group in row.split("|")[6].strip().split("; "):
                names, _ = group.split(" (")
                claims.extend(names.split(", "))
        if len(claims) != 32 or not all(name.isidentifier() for name in claims):
            raise ValueError("Reconcile the tape theorem list with 117j and 117k")
        (tmp / "Probe.v").write_text(
            "From Kernel Require Import ShadowLift ShadowTuring TuringComplete WTuring "
            "UInterp Universal Converse Dialogue TableClerk.\n"
            "Require Import ch23_what_a_run_computes.\nImport FiniteTrialCode.\n"
            + "".join(f"Print Assumptions {name}.\n" for name in claims + ["lift_collision"]))
        compile_source("Probe.v", len(claims) + 1)
        subprocess.run(["coqchk", "-silent", *flags, "Kernel.TableClerk", "TapeViews", "Probe"],
                       cwd=tmp, check=True)


if __name__ == "__main__":
    replay(Path(__file__).resolve().parents[2])
