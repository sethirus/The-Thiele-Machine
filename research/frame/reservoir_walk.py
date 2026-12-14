"""A second finite check by following every state, including wrong votes.

All matrix entries are integers in units of 2^-96. Every rounding is
downwards, including in the repeated squaring steps. No renormalization.
"""
from math import comb

UNIT = 1 << 96


def flips(r: int, ones: int) -> list[int]:
    """One tick. Each wire stays with weight 19, flips with weight 1."""
    ways = [1]
    for i in range(r):
        zero, one = (1, 19) if i < ones else (19, 1)
        nxt = [0] * (len(ways) + 1)
        for j, number in enumerate(ways):
            nxt[j] += zero * number
            nxt[j + 1] += one * number
        ways = nxt
    return ways


def vote(r: int, young: int, old: int) -> int:
    """Count ones after one and two noise steps. Break a tie in favor of zero."""
    def weight(u, v):
        # Two-step stay and flip weights are 19² + 1 and 2*19.
        return 19**(r-u) * 362**(r-v) * 38**v
    return int(weight(r-young, r-old) > weight(young, old))


def matrix(r: int) -> list[list[int]]:
    # Index 2*h+b records the count h just consulted in the young row
    # and the vote b just written, both before the next noise layer.
    noise = [flips(r, h) for h in range(r+1)]
    rows = []
    for aged in noise:
        for b in range(2):
            numerators = [0] * (2*r+2)
            for i, a in enumerate(noise[b*r]):
                for j, c in enumerate(aged):
                    numerators[2*i + vote(r, i, j)] += a*c
            if sum(numerators) != 20**(2*r):
                raise ArithmeticError("lost a noise path")
            rows.append([x*UNIT // 20**(2*r) for x in numerators])
    return rows


def product(a, b):
    columns = tuple(zip(*b, strict=True))
    return [[sum(x*y for x, y in zip(row, col, strict=True)) // UNIT
             for col in columns] for row in a]


def successes(r: int, length: int) -> tuple[int, int]:
    if length < 1 or r < 1 or r % 2 == 0:
        raise ValueError("positive length and positive odd width required")
    # First refresh uses only the youngest copies, ignoring all older wires.
    starts = [[(w*UNIT // 20**r if b == int(2*i > r) else 0)
               for i, w in enumerate(flips(r, r*bit)) for b in range(2)]
              for bit in range(2)]
    step = matrix(r)
    # L-1 actual joint votes, then one test on the final noisy memory.
    while length:
        if length & 1:
            starts = product(starts, step)
        length //= 2
        if length:
            step = product(step, step)
    return sum(starts[0][::2]), sum(starts[1][1::2])


def reference_upper(r: int, length: int) -> int:
    """Round the old sign persistence UP after each multiplication."""
    if length < 2 or r < 1 or r % 2 == 0:
        raise ValueError("at least two steps and positive odd width required")
    bad = sum(comb(r, j)*19**(r-j) for j in range(r//2+1, r+1))
    base = UNIT - (2*bad*UNIT // 20**r)
    result = UNIT
    power = length - 2
    while power:
        if power & 1:
            result = (result * base + UNIT - 1) // UNIT
        base = (base * base + UNIT - 1) // UNIT
        power //= 2
    return result


if __name__ == "__main__":
    for length in (7_000_000_000, 32_000_000_000):
        a, b = successes(15, length)
        print(length, a+b-UNIT, "/", UNIT, "lower", (a+b-UNIT)/UNIT)
    print("reference upper at 13 million", reference_upper(15, 13_000_000)/UNIT)
