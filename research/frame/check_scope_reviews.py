"""Boundary cases for the signed-off definitions and premises in scope_reviews.md."""
from collections import deque
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import inf
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts import check_closure as gate

SPEC = "X:thiele_machine_math_spec:spec:"
PAPER = "X:room_time_erasure:spec:recipe"
ESTABLISHED = "X:thiele_machine_math_spec:def:established"


def expect(condition, reason):
    if not condition:
        raise ValueError(reason)


def beliefs(items, book):
    for number in (17, 53, 107, 108):
        row = items[f"L-{number}"].scope.split("|")
        lines = [line for line in book.splitlines() if line.startswith(fr"{number}.\enspace ")]
        expect(len(lines) == 1 and lines[0].split(" & ")[1] == row[4].strip() == "belief"
               and row[3].strip() in lines[0], f"belief {number}")
    for name in ("second-law", "measurement"):
        label = "spec:" + name
        expect(r"\kind{belief}" in items[SPEC + name].scope, label)
        for source in (book, (ROOT / gate.SPEC).read_text()):
            expect(not re.search(r"\\\w*ref\{[^}]*" + re.escape(label) + r"\}", source),
                   f"Inspect new use of {label}")
    copy = {(x, y): (x, x ^ y) for x, y in product(range(2), repeat=2)}
    expect(all(copy[b] == a for a, b in copy.items()) and copy[1, 0] == (1, 1),
           "copy followed by inverse")
    # Erasing a blank versus erasing a fair bit changes uncertainty
    # even for a fixed close instruction. Rescaling its price changes neither.
    close = {0: 1, 1: 1}
    for starts, loss in [([0], 0), ([0, 1], 1)]:
        images = {close[x] for x in starts}
        expect(len(set(starts)) == len(images) * 2**loss, "erasure multiplicity")
        for price in (1, 2):
            expect(all(price >= close[x] - x for x in starts), "price under rescaling")


def records():
    # Check the backward witness condition against a forward monitor.
    for run in product(("pass", "other", "touch", "raise", "fail"), repeat=5):
        fresh = up = False
        for i, action in enumerate(run):
            if action == "raise" and not up:
                witness = any(run[j] == "pass" and "touch" not in run[j+1:i] for j in range(i))
                expect(fresh == witness, f"bad witness for {run}")
                up = True
            if action in ("touch", "pass"):
                fresh = action == "pass"
    # A true result from a constant checker is no correctness proof.
    rows = ([1, 2], [2, 1])
    agreeing = [x for x in rows if x == sorted(x)]
    expect(len(agreeing) < len(rows), "lying checker")
    cases = list(product((False, True), repeat=4))
    entitled = [c for c in cases if all(c[:3])]
    expect(entitled == [(True, True, True, False), (True, True, True, True)],
           "use must be independent of entitlement")


def frames():
    swap = lambda pair: tuple(1 - x for x in pair)
    diagonal = {(0, 0), (1, 1)}
    expect(set(map(swap, diagonal)) == diagonal and swap((0, 0)) != (0, 0), "frame")
    for a, b in combinations([Fraction(n, 7) for n in range(8)], 2):
        pieces = [((a + i) / 2, (b + i) / 2) for i in (0, 1)]
        expect(sum(end - start for start, end in pieces) == b - a, "preimage length")


def machines():
    # The hidden bit is absent from the base. R1 still checks unreachable states.
    def consistent(update):
        return all(update(box, 0) == update(box, 1) for box in (0, 1))
    expect(consistent(lambda box, hidden: 1) and not consistent(max), "box dependence")
    for run in product(("ask", "check", 0, 1), repeat=5):
        x = e = 0
        passes = set()
        for action in run:
            if action == "check" and x:
                passes.add(e)
            if isinstance(action, int):
                e += 1
                x = action
                expect(e not in passes, "reused edition")
            expect(e not in passes or x, "stale shortcut")
    # Hidden states make both levers injective on the starts, but
    # a collision with a start at the next depth violates horizon two.
    f, g = (0, 3, 2, 3, 4), (0, 1, 4, 3, 4)
    reading = (0, 1, 2, 0, 0)
    for lever, cleared in ((f, 1), (g, 2)):
        expect(all(reading[lever[i]] == (0 if r == cleared else r)
                   for i, r in enumerate(reading)), "wrong lever")
        expect(len(set(lever[:3])) == 3 and len(set(lever)) < 5, "wrong horizon")
    expect(all(f[g[x]] == g[f[x]] for x in range(5)), "commutation")


def events():
    # Stake two out of three is enough, duplicate signatures do not add stake.
    stake = {0: 2, 1: 1}
    def enough(voters):
        return 3 * sum(stake[v] for v in set(voters)) >= 2 * sum(stake.values())
    expect(enough([0]) and not enough([1, 1]), "quorum")
    def net(writes, cold):
        value = cost = 0
        for x in writes:
            cost += 20000 if not value and x else 100
            cost -= 19900 if value and not x else 0
            value = x
        return cost + 2100 * bool(cold and writes)
    expect([net(s, True) for s in ([], [0], [1], [1, 0], [1, 0, 2])]
           == [0, 2200, 22100, 2300, 22300], "cold surcharge or credit")


@lru_cache(None)
def clean(n, s):
    if not n:
        return 0
    if not s or (s == 1 and n > 1):
        return inf
    if n == 1:
        return 1
    return min(clean(i, s) + clean(i, s-1) + clean(n-i, s-1) for i in range(1, n))


@lru_cache(None)
def reach(n, s):
    if not n:
        return 0
    return min(clean(i, s) + reach(n-i, s-1) for i in range(1, n+1)) if s else inf


def pieces(n, s, m):
    # Enumerate cut positions directly, independently of the last-gap recursion.
    for k in range(min(n-1, m)+1):
        for cuts in combinations(range(1, n), k):
            points = (0, *cuts, n)
            yield clean(points[1], s) + sum(
                1 + clean(b-a, s-1) for a, b in zip(points[1:], points[2:]))


def strip(items):
    expect(items[SPEC + "recipe"].scope == items[PAPER].scope, "recipe mismatch")
    for s, m in product(range(1, 5), range(3)):
        limit = 8
        queue = deque([(frozenset(), 0, 0)])
        visited = set()
        first, alone = {}, {}
        while queue:
            board, marks, ticks = queue.popleft()
            if (board, marks) in visited:
                continue
            visited.add((board, marks))
            for x in board:
                first.setdefault(x, ticks)
                if len(board) == 1:
                    alone.setdefault(x, ticks)
            for x in range(1, limit+1):
                supported = x == 1 or x-1 in board
                if x not in board and (not supported or len(board) == s):
                    continue
                used = marks + int(not supported)
                if used <= m:
                    queue.append((board ^ {x}, used, ticks+1))
        k = {a: min(pieces(a, s, m)) for a in range(1, limit+1)}
        for n in k:
            h = min(k[a] + reach(n-a, s-1) for a in range(1, n+1))
            expect((k[n], h) == (alone.get(n, inf), first.get(n, inf)), (s, m, n))
    for h in range(7):
        expect(sum(2**i for i in range(h+1)) == 2**(h+1)-1, "tree")
        triangle = {(r, i) for r in range(h+1) for i in range(h-r+1)}
        expect(len(triangle) == (h+1)*(h+2)//2 and all(
            (r-1, i) in triangle and (r-1, i+1) in triangle for r, i in triangle if r),
            "triangle")
        expect((h, h) in set(product(range(h+1), repeat=2)), "square goal")


def answers():
    # 0 can go to either absorbing state. The branch with a constant
    # observed answer still settles open questions with that answer.
    kept = lambda future, q: len({x in q for x in future}) == 1
    questions = [{i for i in range(3) if mask >> i & 1} for mask in range(8)]
    answers = [1 in q for q in questions if not kept([0, 1, 2], q) and kept([1], q)]
    expect(answers.count(True) == answers.count(False) == 3, "lost kept no")
    def first(stops):
        return next((s for s in (0, 1, 2) if s in stops), None)
    expect([first(x) for x in ([0, 1], [1, 2], [])] == [0, 1, None], "stop")


def premises(items):
    for key in ("L-18", "L-88", "L-114c", SPEC + "pt-lost", SPEC + "physical-ct"):
        expect("assumed" in items[key].scope, key)
    expect(r"\ref{spec:physical-ct}" in items[SPEC + "listing"].scope, "physical premise")
    for capacity in range(1, 5):
        expect(all(len(set(path)) < len(path)
                   for path in product(range(capacity), repeat=capacity+1)), "repeat")
    # A lossless step can hide a difference from a subsystem.
    pairs = list(product(range(2), repeat=2))
    full = [(y, x) for x, y in pairs]
    expect(len(set(full)) == 4 and full[0][0] == full[2][0], "lossless swap")


def reset_premise(items, book):
    premise = items[SPEC + "device-identity"].scope
    expect(r"\kind{assumed}" in premise and r"\sigma(p)\ge0" in premise,
           "second law missing or promoted")
    expect(r"\ref{spec:device-identity}" in items[SPEC + "some-input"].scope,
           "worst input lost its premise")
    expect("same complete reset state" in book and "scratches inside the device" in book,
           "visible versus physical reset")

    def bits(rows):
        # Equiprobable trials, with power-of-two multiplicities.
        from collections import Counter
        counts = Counter(rows)
        n = len(rows)
        expect(n and not n & (n - 1) and all(not m & (m - 1) for m in counts.values()),
               "non-dyadic test data")
        return sum(Fraction(m, n) * (n.bit_length() - m.bit_length())
                   for m in counts.values())

    for starts in [(0,), (0,1), (0,0,1,2), (0,1,2,3)]:
        # Two internal substates per label, preserved at reset.
        cells = [(i,j) for i in starts for j in (0,1)]
        after = [(0,j) for _,j in cells]
        gap = bits(cells) - bits(after)
        expect(gap == bits(starts), "fixed reset accounting")
        bills = [i + 1 for i in starts]
        mixture = Fraction(sum(bills), len(starts)) - gap
        expect(mixture >= 0 and max(bills) >= gap, "known input bound")
    starts = (0, 1, 2, 3)
    retained = [(0, i % 2) for i in starts]
    expect(bits(starts) - bits(retained) == 1 < bits(starts),
           "a common display cannot certify a complete reset")


def replay():
    items = gate.inventory(ROOT)
    beliefs(items, (ROOT / gate.BOOK).read_text())
    records()
    frames()
    machines()
    events()
    strip(items)
    answers()
    premises(items)
    reset_premise(items, (ROOT / gate.BOOK).read_text())
    return (
        "L-17", "L-53", "L-107", "L-108", SPEC + "second-law", SPEC + "measurement",
        "L-29", ESTABLISHED, SPEC + "entitlement", "L-63", "L-34", SPEC + "structure-def",
        "L-114a", SPEC + "box-over-base", SPEC + "edition-machine", SPEC + "levers-def",
        "L-64", SPEC + "fee-bond-budget", SPEC + "casper-def", SPEC + "slot",
        "L-T1", SPEC + "strip", SPEC + "pinned", SPEC + "recipe", PAPER, SPEC + "tree-table",
        "L-110i", SPEC + "kept", SPEC + "computes", SPEC + "computes-relation",
        "L-18", SPEC + "pt-lost", "L-88", "L-114c", SPEC + "physical-ct",
        SPEC + "device-identity",
    )


if __name__ == "__main__":
    print(*replay(), sep="\n")
