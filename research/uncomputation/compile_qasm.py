"""Compile a compute/copy/uncompute OpenQASM 2 oracle to a clean scratch budget."""

import argparse
from collections import Counter, deque
from dataclasses import dataclass
from pathlib import Path
import re


@dataclass(frozen=True)
class Gate:
    op: str
    wires: tuple[str, ...]

    def qasm(self):
        return self.op + " " + ",".join(self.wires) + ";"


@dataclass
class Circuit:
    inputs: int
    scratch: int
    gates: list[Gate]

    def qasm(self):
        lines = [
            "OPENQASM 2.0;",
            'include "qelib1.inc";',
            f"qreg data[{self.inputs}];",
            f"qreg work[{self.scratch}];",
            "qreg answer[1];",
        ]
        return "\n".join(lines + [g.qasm() for g in self.gates]) + "\n"


def wire_index(wire):
    return int(wire[wire.index("[") + 1 : -1])


def parse(text):
    items = [v.strip() for v in re.sub(r"//[^\n]*", "", text).split(";")]
    if items.pop() or items[:2] != ["OPENQASM 2.0", 'include "qelib1.inc"']:
        raise ValueError(
            "expected an OpenQASM 2 program with qelib1.inc and terminated instructions"
        )
    regs = {}
    for name, entry in zip(("data", "work", "answer"), items[2:5]):
        found = re.fullmatch(r"qreg\s+" + name + r"\s*\[([1-9][0-9]*)\]", entry)
        if not found:
            raise ValueError(f"expected positive-width register {name}")
        regs[name] = int(found[1])
    if regs.get("answer") != 1:
        raise ValueError("expected one output bit")
    gates = []
    for entry in items[5:]:
        found = re.fullmatch(r"(x|cx|ccx|reset)\s+(.+)", entry)
        if not found:
            raise ValueError(f"unsupported instruction {entry}")
        wires = tuple(w.strip() for w in found[2].split(","))
        if len(wires) != {"x": 1, "cx": 2, "ccx": 3, "reset": 1}[found[1]] or len(
            set(wires)
        ) != len(wires):
            raise ValueError("invalid gate arity or aliased wires")
        for wire in wires:
            ref = re.fullmatch(r"(data|work|answer)\[(0|[1-9][0-9]*)\]", wire)
            if not ref or int(ref[2]) >= regs[ref[1]]:
                raise ValueError(f"invalid wire {wire}")
        gates.append(Gate(found[1], wires))
    return Circuit(regs["data"], regs["work"], gates)


def oracle(circuit):
    """Extract a topologically ordered scratch DAG, and certify the inverse suffix."""
    count = circuit.scratch
    gates = circuit.gates
    if len(gates) != 2 * count + 1 or gates[count + 1 :] != gates[:count][::-1]:
        raise ValueError("expected one computation per scratch wire, a copy and the inverse sweep")
    for i, gate in enumerate(gates[:count]):
        if gate.op == "reset" or gate.wires[-1] != f"work[{i}]":
            raise ValueError("scratch must be computed once in topological order")
        for w in gate.wires[:-1]:
            if w == "answer[0]" or (w.startswith("work") and wire_index(w) >= i):
                raise ValueError("a node may read only data and earlier nodes")
    if gates[count] != Gate("cx", (f"work[{count - 1}]", "answer[0]")):
        raise ValueError("copy the last computed node into answer[0]")
    return gates[:count]


def parents(gate):
    return [wire_index(w) for w in gate.wires[:-1] if w.startswith("work")]


def shortest_schedule(nodes, slots, marks):
    """Breadth first search on bounded boards. Include the copy and return every slot."""
    if len(nodes) > 12:
        raise ValueError(
            "general exact search supports up to 12 nodes; use a certified chain schedule"
        )
    needs = [sum(1 << j for j in parents(g)) for g in nodes]
    target = len(nodes) - 1
    start = (0, False, 0)
    queue, history = deque([start]), {start: None}
    while queue:
        state = queue.popleft()
        board, copied, spent = state
        if copied and board == 0:
            steps = []
            while history[state] is not None:
                state, op = history[state]
                steps.append(op)
            return steps[::-1]
        moves = []
        if not copied and board & (1 << target):
            moves.append(((board, True, spent), ("copy", target)))
        for i, support in enumerate(needs):
            mask = 1 << i
            if support & board == support:
                if board & mask or board.bit_count() < slots:
                    moves.append(((board ^ mask, copied, spent), ("toggle", i)))
            elif board & mask and spent < marks:
                moves.append(((board ^ mask, copied, spent + 1), ("reset", i)))
        for dest, op in moves:
            if dest not in history:
                history[dest] = state, op
                queue.append(dest)
    raise ValueError("no schedule under this scratch and reset budget")


def lower(nodes, schedule, slots):
    regs = [set() for _ in range(slots)]
    output = []

    def single(i):
        return next(j for j, contents in enumerate(regs) if contents == {i})

    for op, arg in schedule:
        if op == "copy":
            output.append(Gate("cx", (f"work[{single(arg)}]", "answer[0]")))
            continue
        if op == "mix":
            slot, i = arg
        else:
            i = arg
            slot = single(i) if {i} in regs else regs.index(set())
        dest = f"work[{slot}]"
        if op == "reset":
            if regs[slot] != {i}:
                raise ValueError("paid lift must remove a held value")
            output.append(Gate("reset", (dest,)))
            regs[slot].clear()
            continue
        gate = nodes[i]
        controls = tuple(
            f"work[{single(wire_index(w))}]" if w.startswith("work") else w for w in gate.wires[:-1]
        )
        if dest in controls:
            raise ValueError("predecessor must be held in a different slot")
        output.append(Gate(gate.op, (*controls, dest)))
        regs[slot].symmetric_difference_update({i})
    if any(regs):
        raise ValueError("schedule left dirty scratch")
    return output


def chain(nodes):
    return all(parents(g) == ([] if i == 0 else [i - 1]) for i, g in enumerate(nodes))


def certificate_schedule(nodes, mixing):
    if not chain(nodes) or len(nodes) != 29:
        raise ValueError("the five-slot witness requires a 29-node chain")
    source = (Path(__file__).resolve().parents[2] / "monograph/checks/ch22_mixexact.v").read_text()
    if mixing:
        witness = re.search(r"Definition path_29 := \[(.*?)\]\.", source, re.S)[1]
        moves = [("mix", (int(r), int(i) - 1)) for r, i in re.findall(r"\((\d+),(\d+)\)", witness)]
    else:
        block = re.search(
            r"Definition witnesses5 : list \(list nat\) := \[(.*?)\]\.", source, re.S
        )[1]
        paths = re.findall(r"\[([\d;\s]+)\]", block)
        moves = [("toggle", int(i) - 1) for i in paths[28].split(";")]
    return moves + [("copy", 28)] + moves[::-1]


def tree_shape(nodes):
    """Heap numbers (root 1, children 2v and 2v+1) if the scratch DAG is a complete
    binary tree whose leaves read only data, else None."""
    root = len(nodes) - 1
    used = Counter(j for g in nodes for j in parents(g))
    if any(used[i] != 1 for i in range(root)) or used[root]:
        return None
    heap, depth = {root: 1}, {}
    stack = [(root, 0)]
    while stack:
        i, d = stack.pop()
        kids = parents(nodes[i])
        if not kids:
            depth[i] = d
        elif len(kids) == 2:
            for side, j in enumerate(kids):
                heap[j] = 2 * heap[i] + side
                stack.append((j, d + 1))
        else:
            return None
    heights = set(depth.values())
    if len(heap) != len(nodes) or len(heights) != 1:
        return None
    return heap, heights.pop()


def tree_schedule_moves(nodes, slots):
    import tree_schedule

    heap, height = tree_shape(nodes)
    if slots < tree_schedule.reach_stock(height):
        raise ValueError("no schedule under this scratch and reset budget")
    play = tree_schedule.oracle_play(height, slots, polish=len(nodes) <= 63)
    index = {v: i for i, v in heap.items()}
    forward = [("toggle", index[v]) for v in play]
    return forward + [("copy", len(nodes) - 1)] + forward[::-1]


def compile_oracle(circuit, slots, marks=0, classical=False, scheduler="auto"):
    if slots < 1 or marks < 0 or (marks and not classical):
        raise ValueError("positive room required; paid resets require the classical data contract")
    nodes = oracle(circuit)
    if scheduler == "auto":
        if slots == 5 and len(nodes) == 29 and chain(nodes):
            scheduler = "mix"
        elif len(nodes) > 12 and not marks and tree_shape(nodes):
            scheduler = "tree"
        else:
            scheduler = "search"
    if scheduler in ("mix", "pennies"):
        if slots != 5:
            raise ValueError("certified schedules use five slots")
        schedule = certificate_schedule(nodes, scheduler == "mix")
    elif scheduler == "search":
        schedule = shortest_schedule(nodes, slots, marks)
    elif scheduler == "tree":
        if marks or not tree_shape(nodes):
            raise ValueError("the tree planner needs a complete binary tree and no resets")
        schedule = tree_schedule_moves(nodes, slots)
    else:
        raise ValueError("unknown scheduler")
    emitted = Circuit(circuit.inputs, slots, lower(nodes, schedule, slots))
    verify(circuit, emitted, classical)
    return emitted


def symbolic(circuit, classical):
    # A polynomial is its set of square-free monomials with coefficient one in F_2.
    state = {f"data[{i}]": {1 << i} for i in range(circuit.inputs)}
    state["answer[0]"] = {1 << circuit.inputs}
    state.update({f"work[{i}]": set() for i in range(circuit.scratch)})
    for g in circuit.gates:
        dest = g.wires[-1]
        if dest not in state or any(w not in state for w in g.wires):
            raise ValueError("instruction outside register bounds")
        if g.op == "reset":
            if not dest.startswith("work") or (state[dest] and not classical):
                raise ValueError("reset would discard an unrestricted quantum value")
            state[dest] = set()
            continue
        delta = {0}
        for w in g.wires[:-1]:
            out = set()
            for m in delta:
                for n in state[w]:
                    out.symmetric_difference_update({m | n})
            delta = out
        state[dest] ^= delta
    return state


def verify(original, emitted, classical):
    if original.inputs != emitted.inputs:
        raise ValueError("input interface changed")
    expected = symbolic(original, False)
    actual = symbolic(emitted, classical)
    for w, poly in actual.items():
        if w.startswith("work"):
            if poly:
                raise ValueError("nonzero output scratch")
        elif poly != expected[w]:
            raise ValueError(f"wrong output on {w}")


def metrics(circuit):
    ready, counts = {}, Counter()
    for g in circuit.gates:
        tick = 1 + max((ready.get(w, 0) for w in g.wires), default=0)
        for w in g.wires:
            ready[w] = tick
        counts[g.op] += 1
    return dict(
        qubits=circuit.inputs + 1 + circuit.scratch,
        scratch=circuit.scratch,
        gates=sum(counts.values()),
        depth=max(ready.values(), default=0),
        x=counts["x"],
        cx=counts["cx"],
        ccx=counts["ccx"],
        reset=counts["reset"],
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--scratch", required=True, type=int)
    parser.add_argument("--scheduler", choices=["auto", "search", "mix", "pennies", "tree"], default="auto")
    parser.add_argument("--classical-data", action="store_true")
    parser.add_argument("--marks", type=int, default=0)
    args = parser.parse_args()
    print(
        compile_oracle(
            parse(args.input.read_text()),
            args.scratch,
            args.marks,
            args.classical_data,
            args.scheduler,
        ).qasm(),
        end="",
    )
