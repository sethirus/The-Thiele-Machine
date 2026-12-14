"""Exact finite comparison for the two-age reservoir, no simulated ticks."""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import comb


def counts(q: Q, r: int) -> tuple[Q, ...]:
    """Count flipped copies of one bit at retention q."""
    if not 0 < q < 1 or r < 1:
        raise ValueError("need positive width and retention strictly between zero and one")
    p = (1 - q) / 2
    return tuple(comb(r, i) * p**i * (1-p)**(r-i) for i in range(r+1))


def risks(q: Q, r: int) -> tuple[Q, Q]:
    """First vote, then a fixed later vote on the forced-correct trajectory.

    Include all likelihood ties among errors for either original value.
    """
    first, second = counts(q, r), counts(q*q, r)
    one = sum(first[(r+1)//2:], Q(0))
    two = sum((a*b for i, a in enumerate(first) for j, b in enumerate(second)
               if a*b <= first[r-i]*second[r-j]), Q(0))
    return one, two


@dataclass(frozen=True)
class Comparison:
    first: Q
    later: Q
    new_distance_floor: Q
    old_distance_ceiling: Q


def compare(q: Q, r: int, new_steps: int, old_steps: int) -> Comparison:
    """Different lengths of common suffix, with a final test after the noise."""
    if r % 2 != 1 or new_steps < 1 or old_steps < 2:
        raise ValueError("the reference uses odd r and the suffix lengths must fit")
    first, later = risks(q, r)
    # λ^(L-2) ≤ (1+2p)^(-(L-2)). Retain only the first ten terms below.
    n = old_steps - 2
    denominator = sum(comb(n, i)*(2*first)**i for i in range(min(n, 9)+1))
    return Comparison(first, later, 1-2*(first + new_steps*later), 1/denominator)


if __name__ == "__main__":
    result = compare(Q(9, 10), 15, 7_000_000_000, 13_000_000)
    for name, value in vars(result).items():
        print(name, value, float(value))
