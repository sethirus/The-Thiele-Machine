"""Rebuild and check every circuit in the registered compiler comparison."""
from collections import Counter
import csv
from io import StringIO
from pathlib import Path
import os
import subprocess
import sys
from tempfile import TemporaryDirectory

from compile_qasm import parse, symbolic

HERE = Path(__file__).resolve().parent
REV = "9d7e885af1ebfdeab7e8059d13149aadeed8a6d6"
TREE = "9809ddecd4513a99c0c5c72267b544157fbdc79d"
# The fixture name fixes both the number of controls and the permitted schedules.
FIXTURES = {
    "chain4": (5, {"bennett", "midpoint", "search-M0", "search-M1"}),
    "chain7": (8, {"bennett", "midpoint", "search-M0", "search-M1"}),
    "tree7": (8, {"bennett", "search-M0", "search-M1"}),
    "chain29": (30, {"bennett", "midpoint", "pennies", "mix"}),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify_logical(folder, table):
    """Check the target AND directly, even if all the compilers make the same mistake."""
    expected = {f"{shape}-{method}" for shape, (_, choices) in FIXTURES.items() for method in choices}
    require({p.stem for p in folder.glob("*.qasm")} == expected, "wrong circuit inventory")
    for row in csv.DictReader(StringIO(table)):
        name = row["fixture"] + "-" + row["method"]
        require(name in expected and row["status"] == "verified", f"unexpected result: {name}")
        expected.remove(name)
        n = FIXTURES[row["fixture"]][0]
        circuit = parse((folder / (name + ".qasm")).read_text())
        require(circuit.inputs == n, f"changed input count: {name}")
        paid = int(row["method"] == "search-M1")
        state = symbolic(circuit, classical=bool(paid))
        goal = {f"data[{i}]": {1 << i} for i in range(n)}
        goal.update({f"work[{i}]": set() for i in range(circuit.scratch)})
        goal["answer[0]"] = {1 << n, (1 << n) - 1}
        require(state == goal, f"wrong data, answer or scratch: {name}")
        counts = Counter(g.op for g in circuit.gates)
        ready = dict.fromkeys(goal, 0)
        for gate in circuit.gates:
            layer = 1 + max(ready[w] for w in gate.wires)
            ready.update(dict.fromkeys(gate.wires, layer))
        require(counts["reset"] == paid, f"wrong reset contract: {name}")
        totals = dict(qubits=n+1+circuit.scratch, scratch=circuit.scratch, depth=max(ready.values()),
                      gates=len(circuit.gates), schedule_ticks=len(circuit.gates)-1, paid_lifts=paid,
                      **{op: counts[op] for op in ("x", "cx", "ccx", "reset")})
        for key, value in totals.items():
            require(int(row[key]) == value, f"{name}: wrong {key}")
    require(not expected, f"missing measurements: {expected}")


def baseline(repo, room, python):
    # Export only the tracked upstream package. Local edits and unrelated
    # files in a checkout must have no effect on the comparison.
    def git(*args):
        return subprocess.check_output(["git", "--no-replace-objects", "-C", repo, *args])

    require(git("rev-parse", REV + ":unqomp").decode().strip() == TREE, "wrong Unqomp tree")
    package = room / "unqomp"
    package.mkdir()
    for path in git("ls-tree", "-r", "--name-only", TREE).decode().splitlines():
        if path.endswith(".py"):
            dest = package / path
            dest.parent.mkdir(exist_ok=True, parents=True)
            dest.write_bytes(git("show", TREE + ":" + path))
    env = dict(os.environ, PYTHONPATH=str(room), PYTHONNOUSERSITE="1", QISKIT_PARALLEL="FALSE")
    probe = """import sys, importlib.metadata as md, unqomp
from pathlib import Path
print(sys.version.split()[0], *(md.version(d) for d in
      ['pip', 'setuptools', 'numpy', 'networkx', 'decorator', 'qiskit-terra']))
print(Path(unqomp.__file__).resolve())
"""
    got = subprocess.check_output([python, "-c", probe], cwd=room, env=env, text=True)
    require(got.splitlines() == ["3.8.20 24.0 57.5.0 1.19.1 2.5 4.4.2 0.15.2",
                                 str((package / "__init__.py").resolve())], "wrong baseline environment")
    return env


def replay(repo, python):
    require(__debug__ and not os.environ.get("PYTHONOPTIMIZE"), "carry checks need Python assertions")
    with TemporaryDirectory(prefix="compiler-") as tmp:
        room = Path(tmp)
        chains, carry = room / "chains", room / "carry"
        env = baseline(repo, room, python)

        def run(script, path, external=False):
            args = [python if external else sys.executable, str(HERE / script)]
            if not external:
                args.append("--circuits")
            return subprocess.check_output([*args, str(path)], cwd=room, text=True,
                                           env=env if external else None, timeout=300)

        table = run("bench.py", chains)
        verify_logical(chains, table)
        require(table == (HERE / "measurements.csv").read_text(), "logical table changed")
        coherent = run("compare_unqomp.py", chains, external=True)
        require(coherent == (HERE / "unqomp.csv").read_text(), "common basis table changed")
        rows = list(csv.DictReader(StringIO(coherent)))
        wanted = {(shape, m) for shape, (_, methods) in FIXTURES.items()
                  for m in (methods - {"search-M1"}) | {"unqomp"}}
        require(len(rows) == len(wanted) and
                {(r["fixture"], r["method"]) for r in rows} == wanted, "wrong coherent inventory")
        logical = run("carry_lookahead.py", carry)
        reference = run("carry_unqomp.py", carry, external=True)
        require(logical.splitlines() == [
            f"{s} {m} " + ("infeasible" if s == 1 else "39 25" if s >= 3 else
                           "41 29" if m == "pennies" else "41 30")
            for s in range(1, 6) for m in ("pennies", "mix")], "carry schedule changed")
        required = ["unqomp 4 39 26 112 189"]
        for m, narrow in [("mix", "41 30 196 260"), ("pennies", "41 29 196 252")]:
            for s in range(2, 6):
                required.append(f"carry-{m}-{s} {s} " + (narrow if s == 2 else "39 25 184 210"))
        require(reference.splitlines() == required, "carry comparison changed")
    print("COMPILER")


if __name__ == "__main__":
    if not os.environ.get("UNQOMP_REPO") or not os.environ.get("UNQOMP_PYTHON"):
        raise SystemExit("Set UNQOMP_REPO and UNQOMP_PYTHON as described in research/uncomputation/README.md")
    replay(Path(os.environ["UNQOMP_REPO"]).absolute(), Path(os.environ["UNQOMP_PYTHON"]).absolute())
