"""Independent adjudication, including refused requests and post-commit readback."""
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import permutations, product
import json
from pathlib import Path
from random import Random
from statistics import median
import sys

HERE = Path(__file__).resolve().parent
NAMES = ("fee", "bond", "barrier")
CONDS = list(product((0, 4, 32), (96, 128)))


def check(ok, where):
    if not ok:
        raise ValueError(where)


def verify(row, seed, conflicts, budget, policy):
    check((row["seed"], row["conflicts"], row["budget"], row["policy"]) ==
          (seed, conflicts, budget, policy), "trial order")
    # Generate the permutation of indices rather than replaying the collector.
    order = list(range(128))
    Random(seed).shuffle(order)
    receipts, delays = [], []
    seen = defaultdict(set)
    for j, (i, action) in enumerate(zip(order, row["actions"], strict=True)):
        page, reader, value, accepted, ns = action
        key = i // 2 + 1
        negative = i % 2 == 1 and key <= conflicts
        check([page, reader, value] == [key, "AB"[i % 2], -key if negative else key],
              "unmatched request")
        check(type(ns) is int and ns > 0, "invalid delay")
        expected = (not seen[page] or value in seen[page]) if policy == "barrier" else j < budget
        check(accepted is expected, "admission")
        if accepted:
            seen[page].add(value)
            receipts.append([page, reader, value])
            delays.append(ns)
    bad = sorted(p for p in seen if len(seen[p]) > 1)
    n = len(receipts)
    spent = {"fee": n, "barrier": 0, "bond": 2*len(bad)}[policy]
    check(row["reopened"] == sorted(receipts), "durable receipts")
    check(row["contradictions"] == bad, "conflicting pages")
    check(row["peak"] == (n if policy == "bond" else 0) and
          row["balance"] == [budget-spent, 0, spent], "credit conservation")
    check(all(type(row[k]) is int and row[k] > 0 for k in ("cpu_ns", "settle_ns")), "clock")
    return dict(n=n, bad=len(bad), peak=row["peak"], spent=spent,
                cpu=Fraction(row["cpu_ns"], n), settle=row["settle_ns"],
                delay=sorted(delays)[(95*n+99)//100-1])


def scores(path):
    groups = defaultdict(list)
    with Path(path).open() as f:
        meta = json.loads(next(f))
        check(meta["protocol"] == "c4c1021" and
              meta["plan"] == sha256((HERE/"protocol.md").read_bytes()).hexdigest() and
              meta["collector"] == sha256((HERE/"measure.py").read_bytes()).hexdigest(),
              "protocol or collector")
        for seed in range(12):
            for c, b in CONDS:
                for name in list(permutations(NAMES))[seed % 6]:
                    row = json.loads(next(f))
                    groups[c,b,name].append(verify(row, seed, c, b, name))
        check(next(f, None) is None, "extra trials")
    return groups


def rank(groups, condition, omit=None):
    eligible = {}
    for name in NAMES:
        rows = [r for i,r in enumerate(groups[(*condition,name)]) if i != omit]
        if not any(r["bad"] for r in rows):
            eligible[name] = (-sum(r["n"] for r in rows),
                              median(r["cpu"] for r in rows), median(r["delay"] for r in rows))
    best = min(eligible.values())
    return [p for p in eligible if eligible[p] == best]


def summary(groups):
    report = []
    for c,b in CONDS:
        winners = rank(groups, (c,b))
        changes = [s for s in range(12) if rank(groups, (c,b), s) != winners]
        for name in NAMES:
            rows = groups[c,b,name]
            totals = [sum(r[k] for r in rows) for k in ("n","bad","spent")]
            counts = [f"{total} / {median(r[k] for r in rows):g}"
                      for total, k in zip(totals, ("n","bad","spent"))]
            timing = []
            for key in ("cpu","delay","settle"):
                values = [r[key] for r in rows]
                timing.append(" / ".join(f"{float(x)/1000:.2f}" for x in
                                         (median(values), min(values), max(values))))
            verdict = "excluded" if totals[1] else "selected" if name in winners else "eligible"
            if changes:
                verdict += " (unstable)"
            report.append("| " + " | ".join(map(str, [c,b,name,*counts,
                          max(r["peak"] for r in rows),*timing,verdict])) + " |")
    return "\n".join(report)


def replay():
    table = summary(scores(HERE/"trials.jsonl"))
    _, data, _ = (HERE/"results.md").read_text().split("<!-- data -->")
    printed = "\n".join(data.strip().splitlines()[2:])
    check(printed == table, "published measurements")
    print("POLICIES")


if __name__ == "__main__":
    if len(sys.argv) == 2:
        print(summary(scores(sys.argv[1])))
    else:
        replay()
