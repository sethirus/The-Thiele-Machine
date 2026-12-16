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

## The power of time

A positive eigenvector on just part of the reachable set can miss
a power of time. In the four-state example on page four of the draft
one pair grows as 2 to the t and the other as (t+1) times that.
The maximum modulus is two in both pieces.

[The proof in both editions](../../../monograph/desk_degree.tex) gives
an independent derivation of the growth order. The formal result
[DeskGrowth.classification](../DeskGrowth.lean) quantifies over every
finite table, nonempty start set and positive integer allowances. It
uses the exact width in DeskRate, with its cumulative counts, upward
rounding and fixed buttons. For n places, it supplies a maximum
eigenvalue magnitude a, a natural d below n, and positive constants
A and B. For all t at least n+d the width is between
$(t+1)^d a^t/B$ and $A(t+1)^d a^t$.

1. [DeskDiscount](../DeskDiscount.lean) includes retention in the
   maximum. A single policy solves the discounted equation arbitrarily
   close to the boundary. [DeskRational](../DeskRational.lean) clears
   the characteristic determinant with its sign chosen on the right.
   Polynomial identities and the signs of row differences extend the
   solution to an interval.
2. [DeskClip](../DeskClip.lean) and [DeskColumns](../DeskColumns.lean)
   read shifted coefficients through the denominator's first nonzero
   term. All competing rows are tested. The resulting chain includes
   one extra column with a strict margin at every reachable place.
3. At a=1, [DeskRound](../DeskRound.lean) scales the whole array
   together and checks both directions of every tie. [DeskCritical](../DeskCritical.lean)
   trims it and proves the existence of the [integer certificate](certificate.md).
4. At a>1, [DeskProfile](../DeskProfile.lean) uses the extra column
   to absorb the rounding cost with a second base strictly between
   one and a. If the main column vanished, the strict test would
   pass below a. [DeskWave](../DeskWave.lean) bounds every rounded
   step from above and below, even when different rows win.
   DeskGrowth compares the resulting binomial sums with powers of t+1.

Run `python research/frame/growth/check.py .` for a separate exact
enumeration of the policies in the eleven examples of the note.
The [additional regression](../../../tests/test_desk_certificates.py)
uses groups of two or three places feeding successive groups. With
three places and two tickets the unrounded values are
$(3/2)^t$ times partial sums of binomial coefficients. Each rounding
adds less than a column of ones. Its later contribution is bounded
by the same comparison shifted by the time of the error, since a
maximum of sums is subadditive. The partial sums increase with time
and the geometric tail starting at 2/3 sums to two, giving the
factor three used in the test.

The Lean classification is an existence theorem. The six-page
[note](review.tex) proposes finding d by taking the largest pole order
over all policies and subtracting one. The Lean proof uses one
maximizing policy, the reachable seed and a finite array instead.
Agreement with that separate algorithm on the examples does not
certify its general implementation. Prior work remains to be checked.
