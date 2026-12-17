"""Check the paper crosswalk against the live inventory, including prose and tables."""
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


if __name__ == "__main__":
    gaps = check((gate.ROOT / GUIDE).read_text(), gate.inventory(gate.ROOT), gate.REVIEWS)
    if gaps:
        raise SystemExit("Awaiting reviews for " + ", ".join(sorted(gaps)))
    print("Every crosswalk passage has registered checks. Replays are required separately.")
