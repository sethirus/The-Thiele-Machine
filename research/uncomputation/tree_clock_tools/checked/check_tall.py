"""Reconstruct all eighteen tree prefixes. Give Coq only numbered moves."""
from pathlib import Path
from shutil import copyfile
from subprocess import check_output, run
from tempfile import TemporaryDirectory

if __package__:
    from .certification import build_meter
else:
    from certification import build_meter

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[3] / "monograph/checks/ch22_tree_floors.v"
SOURCE = HERE.parent / "thresholds/reports.cpp"
REACH = (3, 4, 6, 8, 13, 18, 26, 36, 52)
CLEAN = (3, 5, 7, 9, 13, 19, 27, 37, 53)


def prefixes(text):
    lines = text.splitlines()
    if len(lines) != 2*len(REACH):
        raise ValueError("need both prefixes for every height")
    for i, line in enumerate(lines):
        h, s, *moves = map(int, line.split())
        tidy = bool(i % 2)
        stock = CLEAN if tidy else REACH
        if h != 1+i//2 or s != stock[i//2]:
            raise ValueError("wrong height or stock")
        size = 2**(h+1)-1
        if len(moves) != 2*size-s-1 or any(v <= 0 or v >= size for v in moves):
            raise ValueError("bad prefix")
        yield h, s, tidy, moves


def certificate(rows):
    yield "From Coq Require Import List. Require Import ch22_tree_floors Fast Tall."
    yield "Import ListNotations."
    for h, s, tidy, moves in rows:
        goal, flag = ("tidy", "true") if tidy else ("paced", "false")
        name = goal + str(h)
        chunks = ["[" + ";".join(map(str, moves[i:i+32])) + "]"
                  for i in range(0, len(moves), 32)]
        yield f"Definition p_{name} : list nat := " + " ++\n".join(chunks) + "."
        final = f"rev_append p_{name} []" if tidy else "[]"
        yield f"Definition w_{name} := p_{name} ++ 0 :: {final}."
        yield f"Theorem ok_{name} : {goal} {h} {s} w_{name}."
        yield f"Proof. apply (floors {h} {s} {flag}); vm_compute; reflexivity. Qed."
        yield f"Print Assumptions ok_{name}."


def main():
    with TemporaryDirectory(prefix="tree-prefix-") as work:
        dest = Path(work)
        exe = dest / "prefixes"
        run(["g++", "-O2", "-std=c++17", str(SOURCE), "-o", str(exe)], check=True)
        rows = prefixes(check_output([exe, "--plays"], text=True))
        proof = dest / "ThresholdPlays.v"
        proof.write_text("\n".join(certificate(rows)) + "\n")
        build_meter(work)
        files = [(BASE, 8), (HERE/"Fast.v", 17), (HERE/"Tall.v", 1), (proof, 18)]
        for file, count in files:
            if file != proof:
                copyfile(file, dest/file.name)
            out = check_output(["coqc", "-q", "-noglob", file.name], cwd=dest, text=True)
            if out.splitlines() != ["Closed under the global context"] * count:
                raise RuntimeError(f"unexpected assumptions in {file.name}")
        run(["coqchk", "-bytecode-compiler", "yes", "-silent", proof.stem], cwd=dest, check=True)
    print("Checked 18 matching tree plays at heights 1 through 9.")


if __name__ == "__main__":
    main()
