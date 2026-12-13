"""Run published Reqomp on the tree and chain fixtures at a fixed number of scratch qubits.

Reqomp: github.com/eth-sri/Reqomp at fd2256e (Paradis, Bichsel and Vechev, Quantum 2024).
Python 3.10 with qiskit 0.39.0, numpy 1.23.1 and matplotlib 3.6.2, then
`pip install -e /path/to/Reqomp`.  Print one CSV row per run:

    python compare_reqomp.py > reqomp.csv

`scratch` is what Reqomp's output actually uses: its qubits less the data and
answer qubits.  Reqomp's budgeted strategy covers ancillas whose dependencies form
a chain.  On a branching dependency it prints "did not have a linear dependency,
falling back to lazy" and keeps one qubit per ancilla whatever budget is asked.
"""

import contextlib
import csv
import io
import sys
from collections import Counter

from qiskit.circuit import AncillaRegister, QuantumRegister
from reqomp.ancilla_circuit import AncillaCircuit


def tree(h):
    n = 2 ** (h + 1)
    data, answer = QuantumRegister(n, "d"), QuantumRegister(1, "t")
    nodes = [AncillaRegister(1, f"a{i}") for i in range(n - 1)]
    circuit = AncillaCircuit(data, *nodes, answer)
    frontier, k = list(data), 0
    while len(frontier) > 1:
        level = []
        for left, right in zip(frontier[::2], frontier[1::2]):
            circuit.ccx(left, right, nodes[k][0])
            level.append(nodes[k][0])
            k += 1
        frontier = level
    circuit.cx(frontier[0], answer[0])
    return circuit, n


def chain(m):
    data, answer = QuantumRegister(m + 1, "d"), QuantumRegister(1, "t")
    nodes = [AncillaRegister(1, f"a{i}") for i in range(m)]
    circuit = AncillaCircuit(data, *nodes, answer)
    previous = data[0]
    for i in range(m):
        circuit.ccx(previous, data[i + 1], nodes[i][0])
        previous = nodes[i][0]
    circuit.cx(previous, answer[0])
    return circuit, m + 1


RUNS = [("tree", h, s) for h, s in [(2, 4), (3, 5), (4, 6), (4, 8), (5, 8), (6, 9), (7, 10)]]
RUNS += [("chain", 31, s) for s in (6, 7, 8, 9)]

if __name__ == "__main__":
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["fixture", "nodes", "asked", "scratch", "toffoli_like", "fallback"])
    for shape, size, asked in RUNS:
        circuit, inputs = tree(size) if shape == "tree" else chain(size)
        log = io.StringIO()
        with contextlib.redirect_stdout(log):
            result = circuit.uncompute(asked)
        ops = Counter(i.operation.name for i in result.data)
        nodes = 2 ** (size + 1) - 1 if shape == "tree" else size
        out.writerow([f"{shape}{size}", nodes, asked, result.num_qubits - inputs - 1,
                      sum(v for k, v in ops.items() if "ccx" in k),
                      "lazy" if "falling back to lazy" in log.getvalue() else ""])
