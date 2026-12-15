"""Check the paid box, reversible copy, quotient and both drawer decisions."""
from pathlib import Path
import subprocess
import tempfile


def replay(root: Path):
    with tempfile.TemporaryDirectory(prefix="handoff-") as folder:
        tmp = Path(folder)
        modules = []

        def compile_source(module, source, count):
            name = module + ".v"
            (tmp / name).write_bytes(source)
            out = subprocess.run(["coqc", "-q", name], cwd=tmp, check=True,
                                 stdout=subprocess.PIPE, text=True).stdout
            if out.splitlines() != ["Closed under the global context"] * count:
                raise ValueError(f"Unexpected assumptions in {name}")
            modules.append(module)

        compile_source("UniversalCertificationCost", (root / "coq/kernel/nfi/UniversalCertificationCost.v").read_bytes(), 1)
        for module, count in [("ch00_the_point", 43), ("ch16_the_next_level", 189),
                              ("ch16_reusable_drawer", 20), ("ch16_drawer_halting", 6),
                              ("DrawerLimit", 1), ("CheckAndKeep", 6)]:
            path = "monograph/checks" if module.startswith("ch") else "research/frame"
            compile_source(module, (root / path / (module + ".v")).read_bytes(), count)

        # These also include the declarations with no Print in the source.
        compile_source("Probe", b"""Require Import ch16_the_next_level ch16_reusable_drawer.
Print Assumptions Handoff.one_upstairs_point.
Print Assumptions Handoff.every_upper_name_occurs.
Print Assumptions Handoff.a_visible_landing_cannot_differ.
Print Assumptions Handoff.outside_recovers_card.
Print Assumptions Handoff.clean_handoff_needs_every_finish.
Print Assumptions ReusableDrawer.rounded_room_spec.
Print Assumptions ReusableDrawer.crossing_decided.
Print Assumptions ReusableDrawer.latch_decided.
""", 8)
        subprocess.run(["coqchk", "-silent", *modules], cwd=tmp, check=True)


if __name__ == "__main__":
    replay(Path(__file__).resolve().parents[2])
