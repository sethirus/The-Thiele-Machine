"""Replay the gate lists from the printed directions and certify the actual files.

Python proposes intermediate Boolean polynomials as checkpoints. Coq checks
each transition and compares the final wires to a separate specification.
"""
from pathlib import Path
import shutil
import subprocess
import tempfile

if __package__:
    from . import and_tree
else:
    import and_tree

HERE = Path(__file__).resolve().parent
INPUTS = [f"x{i}" for i in range(16)]
NAMES = ("ten", "alone", "project", "extend", "shorter", "same_bill", "budget", "splits")


def four(a, b, c, u, v):
    return [(a, b, u), (u, c, v)] * 2


def wrap(before, middle):
    return before + middle + before[::-1]


def printed():
    start = (wrap([(0,1,19), (2,3,18)], [(19,18,20)])
             + wrap([(4,5,18), (6,7,17)], four(18,17,20,16,19))
             + wrap([(8,9,17)], four(10,11,17,19,18)))
    a = wrap([(12,13,17)], four(14,15,17,18,20))
    b = wrap([(18,20,17)], [(19,17,16)])
    yield "balanced", wrap(start, a + b + a[::-1] + b), 56
    start = (wrap([(0,1,19), (2,19,18), (3,18,17)], [(4,17,20)])
             + wrap([(5,20,18), (6,18,17)], [(7,17,19)])
             + wrap([(8,19,17)], [(9,17,18)]) + four(10,18,11,16,17))
    a = four(12,17,13,16,18)
    b = four(14,18,15,17,16)
    yield "regrouped", wrap(start, a + b + a[::-1] + b[::-1]), 54


def normalize(gates):
    return [(min(a,b), max(a,b), t) for a,b,t in gates]


def lists():
    for label, directions, count in printed():
        path = HERE / f"and16-{label}.ccx"
        gates = [tuple(map(int, line.split())) for line in path.read_text().splitlines()]
        if len(gates) != count or normalize(gates) != normalize(directions):
            raise ValueError(f"gate list differs from printed construction: {label}")
        yield label, gates, count, False

    # The original construction with a genuine extra occupied wire.
    level = list(range(16))
    while len(level) > 1:
        level = list(zip(level[::2], level[1::2]))
    recipe = and_tree.plan(and_tree.balanced(4), 4, 1, 0)
    gates = list(and_tree.emit(recipe, level[0], 16, [17,18,19,20], [21]))
    yield "loaned", gates, 56, True


def expr(poly):
    result = "false"
    for term in sorted(poly):
        factors = [name for i,name in enumerate(INPUTS + ["out", "loan"]) if term & (1 << i)]
        product = "(" + " && ".join(factors) + ")"
        result = product if result == "false" else f"(xorb {product} {result})"
    return result


def proof(label, gates, count, loan):
    width = 21 + int(loan)
    state = [{1 << i} for i in range(17)] + [set() for _ in range(4)]
    if loan:
        state.append({1 << 17})
    steps = []
    for a,b,t in gates:
        if not (0 <= a < width and 0 <= b < width and 16 <= t < width and len({a,b,t}) == 3):
            raise ValueError("illegal Toffoli")
        for x in state[a]:
            for y in state[b]:
                state[t] ^= {x | y}
        s = ";".join(map(expr, state))
        steps.append(f"  apply (record_step [{s}]); [cert|].")
    triples = ";".join("(%d,%d,%d)" % g for g in gates)
    scratch = ";false;false;false;false" + (";loan" if loan else "")
    return f"""Definition {label} := [{triples}].
Theorem {label}_works {' '.join(INPUTS)} out {'loan' if loan else ''} :
  length {label} = {count} /\\ forallb (legal 16 {width}) {label} = true /\\
  circuit {label} [{';'.join(INPUTS)};out{scratch}] =
    [{';'.join(INPUTS)};xorb out ({' && '.join(INPUTS)}){scratch}].
Proof.
  split; [reflexivity|]. split; [reflexivity|].
  unfold {label}.
""" + "\n".join(steps) + "\n  cert.\nQed.\n"


HEADER = """From Coq Require Import Bool List Btauto.
Import ListNotations.
Require Import Wires.
Lemma record_step s' s g l t : ccx s g = s' -> circuit l s' = t -> circuit (g::l) s = t.
Proof. intros <- H. exact H. Qed.
Ltac cert := cbv -[andb xorb]; repeat (apply f_equal2; [first [reflexivity|btauto]|]); reflexivity.
"""


def replay():
    if not __debug__:
        raise RuntimeError("the independent truth table checker requires assertions")
    for blank, dirty, free, paid in [(5,0,61,43), (5,1,56,42), (6,0,49,37)]:
        for marks, count in enumerate((free, paid)):
            if and_tree.experiment(16, blank, dirty, marks) != (count, marks, 2**(17+dirty)):
                raise ValueError("recursive truth table or gate count")
    source = HEADER
    names = list(NAMES)
    for label, gates, count, loan in lists():
        result = and_tree.verify(range(16), 16, range(17,21), [21] if loan else [], gates)
        if result != (count, 0, 2**(17+loan)):
            raise ValueError(label)
        source += proof(label, gates, count, loan)
        names.append(label + "_works")
    source += "".join(f"Print Assumptions {n}.\n" for n in names)
    with tempfile.TemporaryDirectory() as work:
        shutil.copyfile(HERE / "Wires.v", Path(work)/"Wires.v")
        (Path(work)/"Lists.v").write_text(source)
        subprocess.run(["coqc", "-q", "Wires.v"], cwd=work, check=True)
        report = subprocess.check_output(["coqc", "-q", "Lists.v"], cwd=work, text=True)
        if report.splitlines() != ["Closed under the global context"] * len(names):
            raise ValueError("changed assumptions in wire proof")
        subprocess.run(["coqchk", "-silent", "Lists"], cwd=work, check=True)
    print("WIRES")


if __name__ == "__main__":
    replay()
