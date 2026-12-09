"""Generate the registered fixtures, compile them and print measured logical resources."""

import argparse
import csv
import sys
from pathlib import Path
from compile_qasm import Circuit, Gate, compile_oracle, lower, metrics, oracle, parse, verify


def fixture(shape, count):
    if shape == "chain":
        rules = [(f"work[{i - 1}]" if i else "data[0]", f"data[{i + 1}]") for i in range(count)]
    else:
        frontier = [f"data[{i}]" for i in range(count + 1)]
        rules = []
        while len(frontier) > 1:
            next_level = []
            for left, right in zip(frontier[::2], frontier[1::2]):
                next_level.append(f"work[{len(rules)}]")
                rules.append((left, right))
            frontier = next_level
    forward = [Gate("ccx", (*pair, f"work[{i}]")) for i, pair in enumerate(rules)]
    return Circuit(
        count + 1,
        count,
        forward + [Gate("cx", (f"work[{count - 1}]", "answer[0]"))] + forward[::-1],
    )


def bridge(start, end):
    if end == start + 1:
        return [end]
    middle = (start + end) // 2
    left = bridge(start, middle)
    return left + bridge(middle, end) + left[::-1]


def midpoint(original):
    path = bridge(-1, original.scratch - 1)
    held, peak = set(), 0
    for i in path:
        held.symmetric_difference_update({i})
        peak = max(peak, len(held))
    forward = [("toggle", i) for i in path]
    gates = lower(
        oracle(original), forward + [("copy", original.scratch - 1)] + forward[::-1], peak
    )
    return Circuit(original.inputs, peak, gates)


def run(folder):
    for shape, count, slots in [("chain", 4, 3), ("chain", 7, 4), ("tree", 7, 4), ("chain", 29, 5)]:
        label = f"{shape}{count}"
        original = fixture(shape, count)
        choices = [("bennett", original, False)]
        if shape == "chain":
            choices.append(("midpoint", midpoint(original), False))
        if count == 29:
            for method in ("mix", "pennies"):
                choices.append((method, compile_oracle(original, slots, scheduler=method), False))
        else:
            for paid in (0, 1):
                try:
                    result = compile_oracle(original, slots, marks=paid, classical=bool(paid))
                except ValueError as error:
                    if str(error) != "no schedule under this scratch and reset budget":
                        raise
                    yield dict(fixture=label, method=f"search-M{paid}", status="infeasible")
                    continue
                choices.append((f"search-M{paid}", result, bool(paid)))
        for method, circuit, classical in choices:
            printed = circuit.qasm()
            checked = parse(printed)
            verify(original, checked, classical)
            if folder:
                (folder / f"{label}-{method}.qasm").write_text(printed)
            data = metrics(checked)
            yield dict(
                fixture=label,
                method=method,
                status="verified",
                schedule_ticks=data["gates"] - 1,
                paid_lifts=data["reset"],
                **data,
            )


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--circuits", type=Path)
    args = ap.parse_args()
    if args.circuits:
        args.circuits.mkdir(parents=True, exist_ok=True)
    fields = "fixture method status schedule_ticks paid_lifts qubits scratch gates depth x cx ccx reset".split()
    writer = csv.DictWriter(sys.stdout, fieldnames=fields, lineterminator="\n")
    writer.writeheader()
    writer.writerows(run(args.circuits))
