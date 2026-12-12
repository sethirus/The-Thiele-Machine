"""Generate or independently check the invariant for the first last-penny jump."""
import argparse
from collections import Counter, deque
import lzma
from pathlib import Path
import shutil
from struct import Struct
import subprocess
import tempfile

CERTIFICATES = Path(__file__).resolve().parents[1] / "monograph/checks/certificates"
ROW = Struct("<QB")
ROOM = 7
TREE_HEIGHT = 5


def predecessor_masks(marks, residue):
    """Number the triangle by level, then the stem from its foot upward."""
    masks = []
    last_row = TREE_HEIGHT if marks == 1 else TREE_HEIGHT - 1
    for depth in range(last_row + 1):
        for offset in range(depth + 1):
            first_child = (depth + 1) * (depth + 2) // 2 + offset
            masks.append((0 if depth == last_row else 3 << first_child, marks == 2 and depth == last_row))
    tree_size = len(masks)
    for height in range(0 if residue else (31 if marks == 1 else 47)):
        predecessor = 0 if height == 0 else tree_size + height - 1
        masks.append((1 << predecessor, False))
    return masks


def generate(path, marks, residue):
    masks = predecessor_masks(marks, residue)
    price = {0: 0}
    pending = deque([0])
    while pending:
        board = pending.popleft()
        cost = price[board]
        used = (board & ((1 << 21) - 1)).bit_count() if residue else board.bit_count()
        for vertex, (guards, hidden_leaves) in enumerate(masks):
            bit = 1 << vertex
            ready = (used + (2 if board & bit else 3) <= ROOM if hidden_leaves
                     else board & guards == guards)
            if not board & bit and (not ready or used == ROOM):
                continue
            after = cost + int(not ready)
            target = board ^ bit
            if residue and target & 1:
                target |= 1 << 21
            if after <= marks and after < price.get(target, marks + 1):
                price[target] = after
                if after == cost:
                    pending.appendleft(target)
                else:
                    pending.append(target)
    with lzma.open(path, "wb") as output:
        for board, cost in sorted(price.items()):
            output.write(ROW.pack(board, cost))


def check(path, marks, residue):
    masks = predecessor_masks(marks, residue)
    limit = 1 << len(masks)
    with lzma.open(path, "rb") as stream:
        raw = stream.read()
    price = dict(ROW.iter_unpack(raw))
    if len(raw) != len(price) * ROW.size or price.get(0) != 0:
        raise ValueError("duplicate board or missing initial board")
    # Check each obligation directly. No traversal order or distance claim
    # from the generator enters the induction.
    for board, cost in price.items():
        used = (board & ((1 << 21) - 1)).bit_count() if residue else board.bit_count()
        if residue:
            forbidden = board >= limit * 2 or (board >= limit and used < 2)
        else:
            forbidden = board >= limit // 2
        if forbidden or used > ROOM or cost > marks:
            raise ValueError(f"invalid invariant row {board}, {cost}")
        for vertex, (guards, hidden_leaves) in enumerate(masks):
            bit = 1 << vertex
            if board & bit:
                successor = board - bit
                ready = used <= ROOM - 2 if hidden_leaves else guards & ~board == 0
                charge = int(not ready)
            else:
                if used >= ROOM or guards & ~board or (hidden_leaves and used > ROOM - 3):
                    continue
                successor, charge = board + bit, 0
            if residue and successor & 1:
                successor |= 1 << 21
            if cost + charge <= marks and price.get(successor, marks + 1) > cost + charge:
                raise ValueError(f"uncovered move from {board} at {vertex}")
    return Counter(price.values())


def verify_with_coq(path, marks, residue):
    root = Path(__file__).resolve().parents[1]
    with tempfile.TemporaryDirectory(prefix="thiele-stem-") as folder:
        work = Path(folder)
        shutil.copyfile(root / "monograph/checks/ch22_stem.v", work / "ch22_stem.v")
        shutil.copyfile(root / "scripts/check_ch22_stem.ml", work / "verify.ml")
        (work / "Extract.v").write_text('''Require Import ch22_stem.
From Coq Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlZInt NArith.
Extract Constant N.eqb => "(=)".
Extract Constant N.pred => "fun n -> max 0 (n-1)".
Extract Constant N.land => "(land)".
Extract Constant N.lor => "(lor)".
Extract Constant N.lxor => "(lxor)".
Extract Constant N.shiftl => "(lsl)".
Extract Constant N.of_nat => "fun n -> n".
Extraction "checker.ml" Stem.check.
''')
        with lzma.open(path, "rb") as packed, (work / "rows").open("wb") as rows:
            shutil.copyfileobj(packed, rows)
        for command in (["coqc", "ch22_stem.v"], ["coqc", "Extract.v"],
                        ["ocamlopt", "-O3", "-o", "verify", "checker.mli", "checker.ml", "verify.ml"],
                        ["./verify", "residue" if residue else str(marks), "rows"]):
            subprocess.run(command, cwd=work, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true")
    parser.add_argument("--coq", action="store_true", help="also run the Coq-extracted checker")
    parser.add_argument("--marks", type=int, choices=[1, 2], default=1)
    parser.add_argument("--residue", action="store_true", help="check occupancy after first reaching the foot root")
    parser.add_argument("--table", type=Path)
    options = parser.parse_args()
    length = 31 if options.marks == 1 else 47
    if options.residue and options.marks != 1:
        parser.error("the residue test uses one mark")
    name = "stem_residue" if options.residue else f"stem_{length}"
    table = options.table or CERTIFICATES / f"{name}.rows.xz"
    if options.generate:
        generate(table, options.marks, options.residue)
    counts = check(table, options.marks, options.residue)
    print(f"{name} closed invariant by paid marks: {sorted(counts.items())}")
    if options.coq:
        verify_with_coq(table, options.marks, options.residue)
