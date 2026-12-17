"""Replay the eleven-place local conditions from the full exported graph rows."""
from functools import lru_cache
from hashlib import sha256
from itertools import groupby
from pathlib import Path
from subprocess import PIPE, run
from sys import argv
from tempfile import TemporaryDirectory

if __package__:
    from .check_supply import compile_modules
    from .local_raises import HERE, array, parse, quotes
else:
    from check_supply import compile_modules
    from local_raises import HERE, array, parse, quotes


def mask(i):
    return 0 if i >= 63 else (1 << i) | mask(2*i+1) | mask(2*i+2)


MASKS = [mask(i) for i in range(63)]


@lru_cache(None)
def branch(i, w):
    if i >= 31:
        return w >> i
    return combine(i, w)


def combine(i, w):
    l, r = 2*i+1, 2*i+2
    a, b = branch(l, w & MASKS[l]), branch(r, w & MASKS[r])
    return (w >> i & 1, min(a, b), max(a, b))


def orbit(w):
    # Cache subtrees only. Keeping every full predecessor costs too much.
    return combine(0, w)


def chunks(items):
    return array(array(items[i:i+80]) for i in range(0, len(items), 80))


def pack(j, price, n):
    if not (0 < j <= 111788 and 0 <= price < 1024 and 0 < n < 1024):
        raise ValueError("Bad address, price or multiplicity")
    return str((j << 20) + (price << 10) + n)


def render(key, lines):
    lifts, facts = parse("".join(lines))
    rows = lifts[key]
    limits = [int(c, 16) for c in reversed(key)]
    try:
        bills, (steps, changes) = quotes(limits, rows, facts[key], stock=11, orbit=orbit)
    finally:
        branch.cache_clear()
    qs = [pack(j, d, sum(1 for _ in group)) for (j, d), group in groupby(bills)]
    ds = array("entries " + chunks([f"({x},{d})" for x, d in rows.get(k, [])]) + "%N"
               for k in range(max(rows)+1))
    sched = array(map(str, limits))
    content = f"""From Coq Require Import List NArith.
Require Import LocalRaises BinaryRaises.
Import ListNotations Packed.
Definition task : Bundle.row := ({sched},{ds},bills {chunks(qs)}%N).
Example enough : fast task=true.
Proof. vm_compute. reflexivity. Qed.
Definition sparse := certify task enough.
Print Assumptions sparse.
"""
    return content, (1, sum(map(len, rows.values())), steps, changes, len(bills), len(qs))


def generate(path, work):
    h = sha256()
    with path.open("rb") as src:
        for block in iter(lambda: src.read(1 << 20), b""):
            h.update(block)
    if h.hexdigest() != "4400e2472806cf38a28e43fb53f01cbcb16bc68e07ac7f7fab4f5518a55c3b3d":
        raise ValueError("Unexpected eleven-place export")
    pending = {line.split()[2] for line in (HERE/"visit11.txt").read_text().splitlines()
               if line.startswith("price ")}
    names = []
    totals = [0]*6
    with path.open() as src:
        for key, group in groupby(src, lambda line: line.split()[1]):
            pending.remove(key)
            text, counts = render(key, group)
            totals = [x+y for x, y in zip(totals, counts)]
            names.append("D"+key)
            (work/(names[-1]+".v")).write_text(text)
    if totals != [66, 313667, 5576953, 101, 1073693, 119872]:
        raise ValueError(totals)
    return names


def main(path):
    with TemporaryDirectory(prefix="eleven-") as td:
        work = Path(td)
        generated = generate(path, work)
        sources = compile_modules(td)
        for name in generated:
            filename = name + ".v"
            print("Checking", name, flush=True)
            result = run(["coqc", "-q", "-noglob", filename], cwd=work,
                         check=True, text=True, stdout=PIPE)
            if result.stdout.splitlines() != ["Closed under the global context"]:
                raise RuntimeError(f"Unexpected assumptions in {filename}\n{result.stdout}")
        run(["coqchk", "-silent", "-bytecode-compiler", "yes", *sources, *generated],
            cwd=work, check=True)
    print("Checked 313667 eleven-place corrections with 1073693 projected requests. "
          "Address and price accuracy remain premises.")


if __name__ == "__main__":
    main(Path(argv[1]))
