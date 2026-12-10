"""Compare the four-bit prefix network in the pinned Unqomp environment."""

import argparse
from pathlib import Path

from qiskit import QuantumCircuit, QuantumRegister, transpile
from unqomp.ancillaallocation import AncillaCircuit, AncillaRegister

from compare_unqomp import signature


def compare(folder):
    forward = QuantumCircuit.from_qasm_file(str(folder / "carry-forward.qasm"))
    regs = {r.name: (AncillaRegister if r.name == "work" else QuantumRegister)(len(r), r.name)
            for r in forward.qregs}
    design = AncillaCircuit(*regs.values())
    for gate, wires, _ in forward.data:
        getattr(design, gate.name)(*[regs[q.register.name][q.index] for q in wires])
    ref = QuantumCircuit.from_qasm_file(str(folder / "carry-reference.qasm"))
    expected = signature(ref)
    circuits = [("unqomp", design.circuitWithUncomputation())]
    circuits.extend((f.stem, QuantumCircuit.from_qasm_file(str(f))) for f in sorted(folder.glob("carry-*.qasm"))
                    if f.stem not in ("carry-forward", "carry-reference"))
    for name, circuit in circuits:
        if signature(circuit) != expected:
            raise ValueError(f"Changed data, output, scratch or relative phase in {name}")
        basis = transpile(circuit, basis_gates=["u1", "u2", "u3", "cx"], optimization_level=0, seed_transpiler=1)
        print(name, len(circuit.qubits) - 13, circuit.size(), circuit.depth(), basis.count_ops().get("cx", 0), basis.depth())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("circuits", type=Path)
    compare(parser.parse_args().circuits)
