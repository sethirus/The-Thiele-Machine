# Which rate can the outside wheel sustain?

The [printed threshold](../../../monograph/desk_threshold.tex) and
[stationary row proof](../../../monograph/desk_spectrum.tex) give a second
route to the exponential base in the [growth draft](review.tex).
They start from the rounded counts in 92d. They use neither the pole
calculation nor an assumption about which rows win in a long run.

## Reproduce

Run `python research/frame/check_desk_limits.py` at the repository root.
The new proof chain is as follows.

1. [DeskThreshold.finite](../DeskThreshold.lean) proves both directions for
   real b > 1. Use the integer sheet after n steps, where n is the number
   of states. A support plateau is permanent and the support cannot grow
   n+1 times. For the constructive direction, the weighted sum ends with
   a term of size at most half the last power of b. For the converse,
   the slack pays the rounding error on every row at every time.
2. [DeskPolicy.eigen](../DeskPolicy.lean) constructs the least passing
   sheet by taking an infimum. Trimming unreachable entries keeps it
   feasible. The compactness argument uses a common scale for the sheet
   and a constant coordinate. At the boundary that coordinate must be zero,
   or we would have a passing sheet at equality. This step uses positive
   rate, since the strict test is only for b > 1.
3. [DeskSpectrum.maximum](../DeskSpectrum.lean) obtains the largest
   modulus over all complex eigenvalues of row selections. Vectors are
   zero off the reachable set. A row outside that set applied to such
   a vector always vanishes, so this is precisely the restriction of
   the matrix. For zero rate the identity attains the base one. For
   positive rate select a maximizing instruction wherever the limiting
   vector is positive and retain the zero coordinates. The upper bound
   applies to every policy and uses the modulus of each component.
   Lean uses natural logs, so exp(c) there is the book's 2 raised to
   the rate in bits.

The [small exact solver](threshold.py) uses elimination on rational
inequalities. It can take exponential space. Its checker verifies the
returned weights directly or combines the original inequalities with
nonnegative multipliers to obtain zero on the left and one on the right.
For example, set both tickets to one on the doubling desk.

```python
from fractions import Fraction
from research.frame.button_room import example
from research.frame.growth.threshold import check, solve

desk = example(True, 1)
for b in (2, 2 + Fraction(1, 10**24)):
    answer = solve(desk, b)
    print(b, check(desk, b, answer))
```

The first answer is false, the second true. The [tests](../../../tests/test_desk_threshold.py)
also check unequal tickets, unreachable high-growth rows and either side
of the Fibonacci boundary. These are implementation tests. The Lean proof
covers the criterion itself for every finite desk under its assumptions.

## Remaining degree question

A positive eigenvector on just part of the reachable set can miss
a power of time. In the four-state example on page four of the draft
one pair grows as 2 to the t and the other as (t+1) times that.
The maximum modulus is two in both pieces. The spectral result alone
does not prove the degree. The [finite certificate](certificate.md)
proves matching bounds when its checks succeed. A complete formal
argument must still derive the pole orders, show that the highest
orders survive all possible row choices, and pay for integer rounding
without adding a spurious power of time. The literature comparison
also remains separate. No priority conclusion follows from these checks.
