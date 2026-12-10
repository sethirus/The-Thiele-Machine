"""Exact gate-count search for one four-bit, two-block carry-lookahead network."""

import argparse
from heapq import heappop, heappush
from pathlib import Path

from compile_qasm import Gate


def a(i):
    return f"data[{i}]"


def b(i):
    return f"data[{4 + i}]"


def out(i):
    return f"answer[{i}]"


# Each tuple is a product XORed into the destination. Integer controls are
# node indices; strings are read-only input wires. Carries enter at zero.
NODES = [
    [(a(0), b(0))],  # 0: carry from bit zero
    [(a(1), b(1)), (a(1), 0), (b(1), 0)],  # 1: low pair generates
    [(a(2), b(2))],  # 2: bit two generates
    [(a(3), b(3)), (a(3), 2), (b(3), 2)],  # 3: high pair generates
    [(x, y) for x in (a(2), b(2)) for y in (a(3), b(3))],  # 4: high pair propagates
]
# SUM[2] takes the low carry. SUM[3] takes its propagated contribution.
# The final carry takes high-generate XOR high-propagate * low-generate.
OUTPUTS = [(2, [(1,)]), (3, [(a(2), 1), (b(2), 1)]), (4, [(3,)]), (4, [(4, 1)])]


def requirements(terms):
    return {1 << c for term in terms for c in term if isinstance(c, int)}


def search(slots, mixed):
    """Dijkstra on scratch multisets and completed output contributions.

    Emit an output contribution on its first opportunity: output wires never
    control a gate, so this commutes with all later work and has fixed cost.
    """
    start = ((0,) * slots, 0)
    price = {start: 0}
    parent = {}
    queue = [(0, start)]
    needs = [requirements(terms) for terms in NODES]
    reads = [requirements(terms) for _, terms in OUTPUTS]
    while queue:
        cost, state = heappop(queue)
        if cost != price[state]:
            continue
        rows, done = state
        if done == (1 << len(OUTPUTS)) - 1 and not any(rows):
            path = []
            while state != start:
                state, move = parent[state]
                path.append(move)
            return path[::-1]
        for idx, word in enumerate(rows):
            if idx and rows[idx - 1] == word:
                continue
            others = rows[:idx] + rows[idx + 1:]
            for node, support in enumerate(needs):
                if not support.issubset(others):
                    continue
                bit = 1 << node
                after = word ^ bit
                if not mixed and (after.bit_count() > 1 or after and after in others):
                    continue
                if after.bit_count() > 2 or (after.bit_count() == 2 and any(w.bit_count() == 2 for w in others)):
                    continue
                new_rows = tuple(sorted((*others, after)))
                new_done = done
                for i, req in enumerate(reads):
                    if req.issubset(new_rows):
                        new_done |= 1 << i
                dest = new_rows, new_done
                new_cost = cost + len(NODES[node])
                if new_cost < price.get(dest, float("inf")):
                    price[dest] = new_cost
                    parent[dest] = state, (word, node, new_done ^ done)
                    heappush(queue, (new_cost, dest))
    return None


def fixed_terms():
    gates = [Gate("cx", (src, out(i))) for i in range(4) for src in (a(i), b(i))]
    for i in (0, 2):
        gates.append(Gate("ccx", (a(i), b(i), out(i + 1))))
    return gates


def emit(terms, rows, target):
    for term in terms:
        wires = tuple(f"work[{rows.index(1 << c)}]" if isinstance(c, int) else c for c in term)
        assert target not in wires
        yield Gate("cx" if len(term) == 1 else "ccx", (*wires, target))


def lower(slots, path):
    rows = [0] * slots
    gates = fixed_terms()
    for word, node, writes in path:
        # Among identical rows choose one leaving each required control intact.
        slot = next(i for i, value in enumerate(rows) if value == word
                    and requirements(NODES[node]).issubset(rows[:i] + rows[i + 1:]))
        controls = rows.copy()
        controls[slot] = -1
        gates.extend(emit(NODES[node], controls, f"work[{slot}]"))
        rows[slot] ^= 1 << node
        for i, (output, terms) in enumerate(OUTPUTS):
            if writes & (1 << i):
                gates.extend(emit(terms, rows, out(output)))
    assert not any(rows)
    return gates


def qasm(slots, gates):
    return '\n'.join(['OPENQASM 2.0;', 'include "qelib1.inc";', 'qreg data[8];',
                      f'qreg work[{slots}];', 'qreg answer[5];', *(g.qasm() for g in gates)]) + '\n'


def verify(slots, gates):
    # Bit-parallel truth table for all 8192 (a, b, initial five-bit output) triples.
    inputs = [sum(1 << v for v in range(8192) if v & (1 << i)) for i in range(13)]
    state = {f"data[{i}]": bits for i, bits in enumerate(inputs[:8])}
    state.update({out(i): inputs[8+i] for i in range(5)})
    state.update({f"work[{i}]": 0 for i in range(slots)})
    ready = {}
    for gate in gates:
        *controls, dest = gate.wires
        delta = state[controls[0]]
        for wire in controls[1:]:
            delta &= state[wire]
        state[dest] ^= delta
        layer = 1 + max(ready.get(w, 0) for w in gate.wires)
        ready.update(dict.fromkeys(gate.wires, layer))
    assert all(state[f"data[{i}]"] == inputs[i] for i in range(8))
    assert all(state[f"work[{i}]"] == 0 for i in range(slots))
    for i in range(5):
        expect = sum(1 << v for v in range(8192) if ((((v & 15) + ((v >> 4) & 15)) ^ (v >> 8)) >> i) & 1)
        assert state[out(i)] == expect
    return max(ready.values())


def reference():
    rows = [1 << i for i in range(5)]
    compute = [g for i, terms in enumerate(NODES) for g in emit(terms, rows, f"work[{i}]")]
    outputs = fixed_terms() + [g for i, terms in OUTPUTS for g in emit(terms, rows, out(i))]
    return compute + outputs, compute[::-1]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--circuits", type=Path)
    folder = parser.parse_args().circuits
    if folder:
        folder.mkdir(parents=True, exist_ok=True)
    forward, inverse = reference()
    assert verify(5, forward + inverse)
    if folder:
        (folder / "carry-forward.qasm").write_text(qasm(5, forward))
        (folder / "carry-reference.qasm").write_text(qasm(5, forward + inverse))
    for slots in range(1, 6):
        for mixed in (False, True):
            path = search(slots, mixed)
            name = "mix" if mixed else "pennies"
            if path is None:
                print(slots, name, "infeasible")
                continue
            gates = lower(slots, path)
            print(slots, name, len(gates), verify(slots, gates))
            if folder:
                (folder / f"carry-{name}-{slots}.qasm").write_text(qasm(slots, gates))
