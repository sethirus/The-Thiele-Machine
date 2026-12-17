"""Check the paper crosswalk against the live inventory, including prose and tables."""
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

from scripts import check_closure as gate

SEALED = "research/papers/sealed_dephasing.tex"
ROOM = "research/papers/room_time_erasure.tex"
GUIDE = "research/papers/review-map.md"
SPEC = "X:thiele_machine_math_spec:spec:"
PAPER = "X:room_time_erasure:"
MEMORY = "X:sealed_dephasing:"

# The first column identifies a passage in the human crosswalk. Each entry
# lists direct checks. Their prerequisites are enforced by the register.
SEALED_ROWS = {
    "§§1–2, one": (MEMORY+"one", "L-91b", SPEC+"dephasing"),
    "§3": ("L-91b", "MEMORY", SPEC+"dephasing"),
    "§4, first theorem": (MEMORY+"theorem", "L-91b"),
    "§4, last-layer": (MEMORY+"last-layer", SPEC+"last-layer", "L-92b", "L-92c"),
    "§5, several pairs": ("JOINT-TEST", MEMORY+"last-layer", "L-91b"),
    "§5, resets and added wires": ("L-91b", SPEC+"reset-wire", SPEC+"dephasing-rate"),
    "§6, numerical table": (MEMORY+"theorem", MEMORY+"last-layer"),
}
PRICE_ROWS = {
    "§§1–2, App. A": ("L-T14", "L-T18", *(PAPER+"spec:"+label for label in
                                        ("recipe", "cut", "lone", "timelaw", "prices"))),
    "§3, unmarked and marked reach": ("L-T29", "L-T33", SPEC+"mixing-wall", SPEC+"mixing-exact"),
    "§3 clock table, App. B move array and exclusion": ("L-T30", "L-T30b", SPEC+"mixing-clock"),
    "§3, cleaning link 16": ("L-T30c",),
    "§4 and App. C, both mark tables, triangle diagram": (
        "L-T22", "L-T26", "T26-FULL", "RETURN-BASE", "RETURN-44", "RETURN-69",
        SPEC+"last-penny", SPEC+"last-penny-reading"),
    "§5, clean construction and exponent": ("L-T25", "L-T25b", SPEC+"wide-room", SPEC+"tree-poly"),
    "§6, small clock table": ("PAPER-CLOCKS", "TREE-CARDS", "TREE-PHOTO", "TREE-NINE", "TREE-TEN"),
    "§6, thm:floors and equality conditions": (PAPER+"thm:floors", "L-T34", "TREE-FILL"),
    "§6, thm:thresholds": (PAPER+"thm:thresholds", "TREE-MERGE", "TREE-BRANCHES",
                          "TREE-FILL", "TREE-PLAN", "L-T27"),
    "§6, three meetings and six ten-slot prices": ("TREE-ROUTES", "TREE-TEN"),
    "§6, reserve, seven and truncated peaks": ("TREE-SPARE", "TREE-SEVEN", "TREE-RANKS"),
    "§6, eleven and twelve": ("TREE-ELEVEN", "TREE-TWELVE", "TREE-ACROSS", "TREE-REACH", "T35-ROOM"),
    "§7, one pass": ("L-T31", SPEC+"or-stream"),
    "§7, permutation table, repeated bound, width two, directory recurrence": (
        "L-T31b", "SCAN", SPEC+"or-stream-reading"),
}


def dependencies():
    return {key for rows in (SEALED_ROWS, PRICE_ROWS) for keys in rows.values() for key in keys}


def check(text, inventory, reviews):
    sections = text.split("\n## ")
    if len(sections) != 3:
        raise ValueError("Unexpected paper sections")
    missing = set()
    for source, rows, section in ((SEALED, SEALED_ROWS, sections[1]), (ROOM, PRICE_ROWS, sections[2])):
        labels = [line.split("|")[1].strip() for line in section.splitlines() if line.startswith("| §")]
        if labels != list(rows):
            raise ValueError(f"Changed passage list for {source}")
        covered = {key for keys in rows.values() for key in keys}
        for key, item in inventory.items():
            if key.startswith("X:") and item.source == source and key not in covered:
                raise ValueError(f"Unmapped result {key}")
        for label, keys in rows.items():
            for key in keys:
                if key not in inventory:
                    raise ValueError(f"Unknown dependency {key}")
                if key not in reviews:
                    missing.add(key)
            if not any(source in reviews[k].files for k in keys if k in reviews):
                raise ValueError(f"No check bound to the paper for {label}")
    return missing


# Zero-based passage within its paper and the review responsible for
# each displayed table in source order. The numerical replay is separate.
TABLES = {
    SEALED: ((6, MEMORY+"last-layer"),),
    ROOM: ((2, "L-T30b"), (4, "L-T22"), (6, "PAPER-CLOCKS"),
           (8, PAPER+"thm:thresholds"), (9, "TREE-ROUTES"), (9, "TREE-TEN"),
           (13, "SCAN"), (2, "L-T30b"), (4, "T26-FULL"), (4, "L-T26")),
}


def instance(inventory, reviews):
    """Number review IDs injectively. Read the actual plan from the gate."""
    plan = reviews["PAPERS"].requires
    index = {key: i for i, key in enumerate(sorted(dependencies() | set(plan)))}

    def ids(keys):
        return "[" + ";".join(str(index[key]) for key in keys) + "]"

    rows = []
    entries = []
    for source, passages in ((SEALED, SEALED_ROWS), (ROOM, PRICE_ROWS)):
        start = len(rows)
        anchors = [k for k, r in reviews.items() if k in index and source in r.files]
        for keys in passages.values():
            rows.append(f"({ids(keys)}, {ids(anchors)})")
        for key, item in inventory.items():
            if item.source == source:
                hits = [n for n, keys in enumerate(passages.values()) if key in keys]
                if not hits:
                    raise ValueError(f"Missing paper review {key}")
                entries.extend(f"({start+n},{index[key]})" for n in hits)
        tables = re.findall(r"\\begin\{(?:array|tabular)\}", (gate.ROOT / source).read_text())
        if len(tables) != len(TABLES[source]):
            raise ValueError(f"Unmapped display in {source}")
        for n, key in TABLES[source]:
            if not 0 <= n < len(passages):
                raise ValueError(f"Unknown passage {source} {n}")
            entries.append(f"({start+n},{index[key]})")
    return f"""From Coq Require Import List.
Require Import Crosswalk.
Import ListNotations.
Definition rows : list passage := [{';'.join(rows)}].
Definition entries : list (nat * nat) := [{';'.join(entries)}].
Definition plan : list nat := {ids(plan)}.
Theorem both_papers : reviewed rows entries plan.
Proof. apply least_plan; vm_compute; reflexivity. Qed.
Print Assumptions both_papers.
"""


def replay(source):
    with tempfile.TemporaryDirectory(prefix="paper-reviews-") as tmp:
        shutil.copyfile(gate.ROOT / "research/papers/Crosswalk.v", Path(tmp) / "Crosswalk.v")
        (Path(tmp) / "Papers.v").write_text(source)
        for name in ("Crosswalk", "Papers"):
            out = subprocess.check_output(["coqc", name+".v"], cwd=tmp, text=True)
            if out.splitlines() != ["Closed under the global context"]:
                raise ValueError(f"Unexpected assumptions for {name}: {out}")
        subprocess.run(["coqchk", "-silent", "-bytecode-compiler", "yes", "Crosswalk", "Papers"], cwd=tmp, check=True)


if __name__ == "__main__":
    inventory = gate.inventory(gate.ROOT)
    gaps = check((gate.ROOT / GUIDE).read_text(), inventory, gate.REVIEWS)
    if gaps:
        raise SystemExit("Awaiting reviews for " + ", ".join(sorted(gaps)))
    replay(instance(inventory, gate.REVIEWS))
    print("Coq checked the direct review plan for both papers. Replay each dependency separately.")
