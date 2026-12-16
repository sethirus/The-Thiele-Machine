"""Independent computations accompanying completion_pass.md and its proof prerequisites."""
from collections import Counter, deque
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial, log, prod
from pathlib import Path
import subprocess

SPEC = "X:thiele_machine_math_spec:spec:"


def check(ok, subject):
    if not ok:
        raise ValueError(subject)


def entropy(weights):
    total = sum(weights)
    return sum(x / total * log(total / x) for x in weights if x)


def printed_units(text):
    rows = {
        "What did the tilt change?": (r"(0.71\pm0.03)kT", r"(0.05\pm0.03)kT"),
        "Does the material matter?": (r"(1.45\pm0.35)kT", r"(1.45-\ln 2)/0.35"),
        "What did the controls know?": (r"(0.53\pm0.005)kT", r"0.78\times0.693"),
    }
    for label, values in rows.items():
        matches = [line for line in text.splitlines() if line.startswith(label + " & ")]
        check(len(matches) == 1 and all(x in matches[0] for x in values), label)


def check_precision():
    folder = Path(__file__).resolve().parent
    book = folder.parents[1] / "monograph"
    printed_units((book / "monograph.tex").read_text(encoding="utf-8"))
    run = subprocess.run(["lake", "env", "lean", str(folder / "Precision.lean")],
                         cwd=book / "checks/lean", text=True, check=True, stdout=subprocess.PIPE)
    reports = [f"'Precision.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
               for name in ("magnetic", "tilted", "control", "feedback", "nominal")]
    check(run.stdout.splitlines() == reports, "Unexpected assumptions in quoted-unit arithmetic")


def thermal():
    # Follow every start, including zero-mass ones in the permutation test.
    bits = range(2)
    pairs = list(product(bits, repeat=2))
    triple = list(product(bits, repeat=3))

    def trial(states, allowed, move, invertible=True):
        image = [move(*s) for s in states]
        check(set(image) <= set(states), "leaves carrier")
        check((len(set(image)) == len(states)) == invertible, "losslessness")
        starts = [s for s in states if allowed(*s)]
        check(Counter(x[0] for x in starts) == {0: len(starts)//2, 1: len(starts)//2}
              and all(move(*s)[0] == 0 for s in starts), "reset")
        return starts

    trial(pairs, lambda m, b: True, lambda m, b: (0, b), False)
    trial(pairs, lambda m, b: not b, lambda m, b: (b, m))
    trial(pairs, lambda m, b: b == m, lambda m, b: (m ^ b, b))
    trial(triple, lambda m, b, d: not d, lambda m, b, d: (d, b, m))
    trial(triple, lambda m, b, d: d == b,
          lambda m, b, d: (1-m, 1-b, d) if m == (b == d) else (m, b, d))
    parity = trial(triple, lambda m, b, d: d == m ^ b, lambda m, b, d: (m ^ b ^ d, b, d))
    for i in (0, 1):
        check(Counter((s[i], s[2]) for s in parity) == Counter(pairs), "pairwise independence")
    check(-log(3)/4 < -(log(2)-entropy([1, 3])) < 0, "negative temperature")
    # Perfect symmetric reset as a limit of swaps with a colder population.
    for odds in (1, 2, 3, 10, 100, 1000):
        drop = log(2) - entropy([odds, 1])
        heat = log(odds) * (0.5 - 1/(odds+1))
        check(heat >= drop >= 0 and (heat == drop) == (odds == 1), "finite gap")
    check(abs(entropy([3, 1, 1, 1])-entropy([1, 1, 1])-log(2)+log(3)/2) < 1e-12,
          "asymmetric settings")
    check(2.16 < (1.45-log(2))/0.35 < 2.17, "magnetic device, quoted numbers")


def walker():
    for p in (F(1, 3), F(1, 2), F(3, 5)):
        mean = F()
        for path in product((-1, 1), repeat=10):
            forward = prod(p if step == 1 else 1-p for step in path)
            reverse = prod(p if step == -1 else 1-p for step in reversed(path))
            check(forward/reverse == (p/(1-p))**sum(path), "path reversal")
            mean += forward * sum(path)
        check(mean == 10*(2*p-1), "average heat coefficient")


def motion():
    for n in range(2, 24):
        for step in range(1, n):
            def kick(x):
                return step * (x*x + 1)
            def move(x, v):
                w = (v + kick(x)) % n
                return ((x + step*w) % n, w)
            cells = list(product(range(n), repeat=2))
            check({move(*s) for s in cells} == set(cells), "volume of shear pair")
            for x, v in cells:
                y, w = move(x, v)
                z = (y - step*w) % n
                check((z, (w-kick(z)) % n) == (x, v), "reverse order")
    # Velocity dependence can destroy area while leaving uniqueness intact.
    check(len({(x, 0) for x, v in cells}) < len(cells), "collapse control")


def rounded(p, gap):
    def fl(x):
        unit = 1 << max(0, abs(x).bit_length() - p)
        return round(F(x, unit)) * unit
    return Counter((fl((a << gap) + b), fl((a << gap) - b))
                   for a, b in product(range(1 << (p-1), 1 << p), repeat=2))


def butterfly():
    for p in range(3, 9):
        counts = [rounded(p, d) for d in range(p+3)]
        n = 1 << (p-1)
        check(max(counts[0].values()) == 2 and
              4*list(counts[0].values()).count(2) < n*n, "collision fraction")
        check(len(counts[-2]) > n and set(counts[-1].values()) == {n}, "sharp gap")
        products = [prod(c**c for c in out.values()) for out in counts[1:]]
        check(products == sorted(products), "entropy comparison")
        if p == 4:
            check(list(map(len, counts)) == [52, 56, 32, 20, 13, 9, 8], "widths")
    # tan(theta/2)=1/2, sin(theta)=4/5
    for x, y in product(range(64), repeat=2):
        u = (x - round(F(y, 2))) % 64
        v = (y + round(F(4*u, 5))) % 64
        w = (u - round(F(v, 2))) % 64
        a = (w + round(F(v, 2))) % 64
        b = (v - round(F(4*a, 5))) % 64
        check(((a + round(F(b, 2))) % 64, b) == (x, y), "inverse shear")


def bills():
    for w in range(1, 13):
        fibre = Counter(0 for _ in range(2**w))
        check(max(fibre.values()) == 2**w and entropy([1]) == 0 and
              abs(entropy([1]*(2**w)) - w*log(2)) < 1e-11, "word preparation")
    for n in range(2, 8):
        orders = Counter(tuple(sorted(x)) for x in permutations(range(n)))
        check(list(orders.values()) == [factorial(n)], "sort")
    # Actual distances, without using the price recursion. At a finite deadline
    # exclude every smaller mark budget, including unattainable targets.
    for slots in range(2, 5):
        cap = (1 << slots) - 1 + (2 << (slots-2))
        start = (0, 0)
        q = deque([start])
        dist = {start: 0}
        fastest = {}
        while q:
            board, used = q.popleft()
            t = dist[board, used]
            if board:
                for m in range(used, 3):
                    fastest.setdefault((board.bit_length(), m), t)
            for i in range(cap):
                bit = 1 << i
                nxt = board ^ bit
                if nxt.bit_count() > slots:
                    continue
                guarded = i == 0 or board & (bit >> 1)
                if not guarded and (used == 2 or not board & bit):
                    continue
                state = nxt, used + int(not guarded)
                if state not in dist:
                    dist[state] = t+1
                    q.append(state)
        for m in range(3):
            wall = (1 << slots)-1 + (m << (slots-2))
            pace = slots*(slots+1)//2 + (slots-1)*m
            check(max(i for i, j in fastest if j == m) == wall, "reach")
            check(max(i for (i, j), t in fastest.items()
                      if j == m and t == 2*i-slots) == pace, "linear time")
        for target in range(1, cap+1):
            for deadline in range(fastest[target, 2], fastest.get((target, 0), 80)+1):
                feasible = [m for m in range(3) if fastest.get((target, m), 10**6) <= deadline]
                check(feasible == list(range(min(feasible), 3)), "deadline monotonicity")


def configurations():
    # Projection onto the registers alone loses the selected instruction.
    program = (lambda x: x+1, lambda x: 2*x)
    for x in range(2, 15):
        check(program[0](x) != program[1](x), "program counter witness")
    # A fixed table and a complete state suffice even across erasing steps.
    if __package__:
        from .check_turing_source import run
    else:
        from check_turing_source import run
    table = {("b", None): ("c", "0", 1), ("c", None): ("e", None, -1),
             ("e", "0"): ("b", None, 0)}
    for t in range(16):
        state, head, tape, prints = run(table, 3*t)
        check((state, head, tape, prints) == ("b", 0, {}, "0"*t), "cycle with erased tape")


def replay():
    thermal()
    walker()
    motion()
    butterfly()
    bills()
    configurations()
    return ("X:thiele_machine_math_spec:remark-after-spec:turing",
            "L-73", "L-73e", "L-73f", "L-78", "L-82", "L-84", "L-T11",
            *(SPEC + suffix for suffix in
              ("landauer", "floor-conditions", "ldb", "rounding-reading", "energy")))


if __name__ == "__main__":
    check_precision()
    print(*replay(), sep="\n")
