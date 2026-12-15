"""Check the general history proofs and both concrete recording schemes."""
from pathlib import Path
import subprocess
import tempfile


def replay(root: Path):
    with tempfile.TemporaryDirectory(prefix="check-history-") as folder:
        tmp = Path(folder)
        (tmp / "minimal").mkdir()
        flags = ["-Q", "minimal", "Minimal"]

        def compile_source(path, count):
            out = subprocess.run(["coqc", "-q", *flags, path], cwd=tmp, check=True,
                                 stdout=subprocess.PIPE, text=True).stdout
            if out.splitlines() != ["Closed under the global context"] * count:
                raise ValueError(f"Unexpected assumptions in {path}")

        for module, count in [("Representation", 0), ("SliceCore", 15), ("CompleteHost", 21),
                              ("SlicedEstablishment", 0), ("EditionCapacity", 0)]:
            name = "minimal/" + module + ".v"
            (tmp / name).write_bytes((root / name).read_bytes())
            compile_source(name, count)
        for name, count in [("coq/kernel/nfi/UniversalCertificationCost.v", 1),
                            ("monograph/checks/ch08_check_then_raise.v", 0),
                            ("research/frame/CheckHistory.v", 4)]:
            (tmp / Path(name).name).write_bytes((root / name).read_bytes())
            compile_source(Path(name).name, count)
        (tmp / "Probe.v").write_text("""From Minimal Require Import Representation SlicedEstablishment EditionCapacity.
Require Import ch08_check_then_raise CheckHistory.
Print Assumptions Witness.clean_start_exact_history.
Print Assumptions Witness.exact_ever_checked_meaning.
Print Assumptions a_raise_follows_a_passing_check_with_nothing_touched.
Print Assumptions the_thing_raised_on_is_the_thing_checked.
Print Assumptions independent_profiles_capacity.
Print Assumptions bitmask_capacity_attained.
Print Assumptions edition_history_capacity.
Print Assumptions no_finite_history_cover.
Print Assumptions model_attains_exact_profile_count.
Print Assumptions exact_edition_queries.
Print Assumptions common_workspace.
""")
        compile_source("Probe.v", 11)
        subprocess.run(["coqchk", "-silent", *flags, "CheckHistory", "Minimal.SlicedEstablishment",
                        "Minimal.EditionCapacity", "ch08_check_then_raise", "Probe"], cwd=tmp, check=True)


if __name__ == "__main__":
    replay(Path(__file__).resolve().parents[2])
