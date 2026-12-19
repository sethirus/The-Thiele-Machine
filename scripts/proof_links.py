"""Find review links for every book and research Coq/Lean source.

This records file links. A review may depend on a source for just one
lemma. A file link alone never discharges a review or an auxiliary lemma.
"""
import argparse
from collections import defaultdict
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from scripts import check_closure as gate


BOOK = "monograph/checks/"
FRAME = "research/frame/"
CLOCKS = "research/uncomputation/tree_clock_tools/checked/"

# These are supplementary calculations adjacent to a claim. Their role
# differs from the direct dependencies pinned in gate.REVIEWS.
EXAMPLES = {
    BOOK + "ch00_free_breaker_odds.v": (38, ("L-P18", "L-P19b", "L-90")),
    BOOK + "ch00_free_breaker_shannon.v": (54, ("L-P18", "L-73b")),
    BOOK + "ch00_free_breaker_quantum.v": (3, ("L-P18", "L-91")),
    BOOK + "ch15_halving_and_piles.v": (8, ("L-51b",)),
    BOOK + "ch20_dome.v": (42, ("L-83",)),
    BOOK + "ch22_stem.v": (1, ("L-T26",)),
}
SUPPLEMENTS = {
    **{path: ids for path, (_, ids) in EXAMPLES.items()},
    BOOK + "lean/ThieleBook.lean": ("BUILD",),
    FRAME + "OneBath.v": ("L-116b",),
    FRAME + "TwoWheel.lean": ("DESK-RESERVE",),
    FRAME + "advance/Kept.lean": ("ADVANCE",),
    FRAME + "Connected.lean": ("BREAKTHROUGH",),
    FRAME + "Root.v": ("ROOT",),
    FRAME + "Forced.v": ("ROOT",),
    FRAME + "RootPremises.v": ("ROOT",),
    FRAME + "Closed.v": ("ROOT",),
    FRAME + "ClosedNoisy.v": ("ROOT",),
    FRAME + "OnePress.lean": ("ROOT",),
    FRAME + "GraphPrice.v": ("ROOT-TREE",),
    FRAME + "CopyMemory.v": ("ROOT",),
    FRAME + "RootStrip.v": ("ROOT-STRIP",),
    FRAME + "StripPrice.v": ("ROOT-STRIP",),
    FRAME + "OpaqueRegisters.v": ("ROOT-STRIP",),
    FRAME + "RootGraph.v": ("ROOT-TREE",),
    FRAME + "RootTree.v": ("ROOT-TREE",),
    FRAME + "RootTreeAll.v": ("ROOT-TREE",),
    FRAME + "RootTreeRoom.v": ("ROOT-TREE",),
    FRAME + "RootMix.v": ("ROOT-MIX",),
    FRAME + "RootMixFive.v": ("ROOT-MIX",),
    FRAME + "MixPrice.v": ("ROOT-MIX",),
    "research/uncomputation/algebraic/Kept.lean": ("ROOT-PARTS",),
    FRAME + "Machine.lean": ("ROOT-LEAN",),
    "research/uncomputation/tree_marks/Marginal.v": ("MARK-SPEED",),
    **{CLOCKS + name + ".v": ("T35-DIST",) for name in
       ("Address", "Address11", "Address12", "CardDistances", "CardQuotes",
        "FinishCards", "RejectAddress")},
}


def sources(root):
    for folder in (BOOK, "research"):
        for directory, children, files in os.walk(root / folder):
            # Lake dependency checkouts and compiled artifacts are external.
            children[:] = [part for part in children if part != ".lake"]
            for name in files:
                if name.endswith((".v", ".lean")):
                    yield (Path(directory) / name).relative_to(root).as_posix()


def links(root):
    inventory = gate.inventory(root)
    direct = defaultdict(set)
    for key, review in gate.REVIEWS.items():
        for path in review.files:
            if path.endswith((".v", ".lean")) and path.startswith((BOOK, "research/")):
                direct[path].add(key)
    actual = set(sources(root))
    unknown = {key for ids in SUPPLEMENTS.values() for key in ids} - inventory.keys()
    unmapped = actual - direct.keys() - SUPPLEMENTS.keys()
    stale = (direct.keys() | SUPPLEMENTS.keys()) - actual
    duplicate = direct.keys() & SUPPLEMENTS.keys()
    if unknown or unmapped or stale or duplicate:
        raise ValueError(f"unknown IDs {sorted(unknown)}, unmapped {sorted(unmapped)}, "
                         f"missing {sorted(stale)}, now direct {sorted(duplicate)}")
    for path in sorted(actual):
        if path in direct:
            yield path, "dependency", sorted(direct[path])
        else:
            yield path, "supplement", SUPPLEMENTS[path]


def replay_examples(root):
    with TemporaryDirectory() as folder:
        modules = []
        for path, (count, _) in EXAMPLES.items():
            src = root / path
            (Path(folder) / src.name).write_bytes(src.read_bytes())
            output = subprocess.check_output(["coqc", "-q", "-noglob", src.name],
                                             cwd=folder, text=True)
            if output.splitlines() != ["Closed under the global context"] * count:
                raise ValueError(f"Check the assumptions in {path}")
            modules.append(src.stem)
        subprocess.run(["coqchk", "-silent", "-bytecode-compiler", "yes", *modules],
                       check=True, cwd=folder)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list", action="store_true", help="Print tab-separated paths and review IDs")
    parser.add_argument("--replay", action="store_true", help="Also kernel-check the six companion examples")
    args = parser.parse_args()
    rows = list(links(gate.ROOT))
    if args.list:
        for path, kind, ids in rows:
            print(path, kind, " ".join(ids), sep="\t")
    else:
        count = sum(kind == "dependency" for _, kind, _ in rows)
        print(f"{len(rows)} proof sources, {count} direct dependencies, {len(rows)-count} supplements.")
    if args.replay:
        replay_examples(gate.ROOT)


if __name__ == "__main__":
    main()
