"""Replay with Python 3.8, the pinned Unqomp and its Qiskit Terra 0.15.2 API."""

import argparse
import csv
from functools import lru_cache
from pathlib import Path
import sys
import numpy as np
from qiskit import QuantumCircuit, QuantumRegister, transpile
from qiskit.quantum_info import Operator
from unqomp.ancillaallocation import AncillaCircuit, AncillaRegister


def uncompute(original):
    regs = {r.name: r for r in original.qregs}
    x = QuantumRegister(len(regs["data"]), "data")
    y = QuantumRegister(1, "answer")
    work = AncillaRegister(len(regs["work"]), "work")
    design = AncillaCircuit(x, y, work)
    refs = {"data": x, "answer": y, "work": work}
    for inst, wires, _ in original.data[: len(work) + 1]:
        getattr(design, inst.name)(*[refs[q.register.name][q.index] for q in wires])
    return design.circuitWithUncomputation()


def add(a, b, scale=1):
    result = dict(a)
    for term, coeff in b.items():
        value = (result.get(term, 0) + scale * coeff) % 4
        if value:
            result[term] = value
        else:
            result.pop(term, None)
    return result


def multiply(a, b):
    result = {}
    for m, c in a.items():
        for n, d in b.items():
            key = m | n
            result[key] = (result.get(key, 0) + c * d) % 4
    return {k: v for k, v in result.items() if v}


def interpolate(values):
    # Finite differences on the cube give the multilinear coefficients modulo four.
    coefs = list(values)
    for i in range((len(values) - 1).bit_length()):
        for mask in range(len(values)):
            if mask & (1 << i):
                coefs[mask] = (coefs[mask] - coefs[mask ^ (1 << i)]) % 4
    return coefs


def evaluate(values, inputs):
    result = {}
    for mask, c in enumerate(interpolate(values)):
        if c:
            monomial = {0: 1}
            for i, x in enumerate(inputs):
                if mask & (1 << i):
                    monomial = multiply(monomial, x)
            result = add(result, monomial, c)
    return result


@lru_cache(None)
def local_table(inst_name):
    # Instances here are fixed gates with no continuous parameters.
    from qiskit.circuit.library import CCXGate, CXGate, RCCXGate, XGate

    gate = {"ccx": CCXGate, "cx": CXGate, "rccx": RCCXGate, "x": XGate}[inst_name]()
    matrix = Operator(gate).data
    outputs = []
    phases = []
    for column in matrix.T:
        nonzero = np.flatnonzero(np.abs(column) > 1e-8)
        if len(nonzero) != 1:
            raise ValueError("gate is outside the monomial-unitary fragment")
        j = int(nonzero[0])
        phase = min(range(4), key=lambda k: abs(1j**k - column[j]))
        if abs(column[j] - 1j**phase) > 1e-8:
            raise ValueError("gate phase is outside the exact four-phase alphabet")
        outputs.append(j)
        phases.append(phase)
    return outputs, phases


def signature(circuit):
    state = {}
    phase = {}
    inputs = len(next(r for r in circuit.qregs if r.name == "data"))
    for q in circuit.qubits:
        key = q.register.name
        state[q] = (
            {1 << q.index: 1} if key == "data" else {1 << (inputs + q.index): 1} if key == "answer" else {}
        )
    for inst, wires, _ in circuit.data:
        if inst.params:
            raise ValueError("unsupported parameterized gate")
        outs, phases = local_table(inst.name)
        bits = [state[q] for q in wires]
        phase = add(phase, evaluate(phases, bits))
        for i, q in enumerate(wires):
            state[q] = evaluate([(v >> i) & 1 for v in outs], bits)
    if any(poly for q, poly in state.items() if q.register.name not in ("data", "answer")):
        raise ValueError("uncleared ancilla")
    phase.pop(0, None)  # Ignore only global phase.
    return {
        (q.register.name, q.index): poly
        for q, poly in state.items()
        if q.register.name in ("data", "answer")
    }, phase


def main(folder):
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(
        [
            "fixture",
            "method",
            "qubits",
            "logical_gates",
            "logical_depth",
            "ccx",
            "rccx",
            "basis_gates",
            "basis_cx",
            "basis_depth",
        ]
    )
    for file in sorted(folder.glob("*-bennett.qasm")):
        label = file.stem.split("-")[0]
        original = QuantumCircuit.from_qasm_file(str(file))
        expected = signature(original)
        instances = [("unqomp", uncompute(original))]
        for src in sorted(folder.glob(label + "-*.qasm")):
            if "search-M1" not in src.stem:
                instances.append(
                    (src.stem[len(label) + 1 :], QuantumCircuit.from_qasm_file(str(src)))
                )
        for method, circuit in instances:
            if signature(circuit) != expected:
                raise ValueError(f"{label} {method}: output, scratch or relative phase changed")
            basis = transpile(
                circuit,
                basis_gates=["u1", "u2", "u3", "cx"],
                optimization_level=0,
                seed_transpiler=1,
            )
            ops = circuit.count_ops()
            writer.writerow(
                [
                    label,
                    method,
                    len(circuit.qubits),
                    circuit.size(),
                    circuit.depth(),
                    ops.get("ccx", 0),
                    ops.get("rccx", 0),
                    basis.size(),
                    basis.count_ops().get("cx", 0),
                    basis.depth(),
                ]
            )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("circuits", type=Path)
    main(parser.parse_args().circuits)
