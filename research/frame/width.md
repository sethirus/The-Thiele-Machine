# How wide does the noise have to be?

Give me a fresh sheet every morning. I can throw the whole thing
away at night. Is that as good as having as many places as I like
on the sheet? [Both printed editions](../../monograph/phase_width.tex)
give the same leading answer for two different jobs.

Fix the flip chance p and the margin δ strictly between zero and a
half. Take T positive whole days and choose a positive width n
before the start.

* On each day prepare a distribution on n bits and choose a reader
  giving a probability of ringing for each string. If someone
  substitutes a uniform string the reader must ring with probability
  at least half. With only independent flips the expected number of
  false alarms over all T days must be at most 1/2 − δ. Each day
  has its own specified preparation and reader.
* Leave one half of a Bell pair alone. Encode the other half on n
  wires, apply independent random sign flips to all n at every tick
  and allow any local quantum channel after each layer. No memory
  passes between ticks outside those wires. Require a final decoded
  Bell score at least 1/2 + δ. This includes throwing away a whole
  note and replacing it with zeros between votes.

The least widths for the two jobs are each asymptotic to
ln(T)/a, with a = −ln(2√(p(1−p))). Their ratio tends to one.
This says nothing about converting a given card reader into a
quantum circuit. [The separate reset bill](refill.md) matters
when clean wires are rationed.

## Where the common bound enters

Write d = ln((1−p)/p)/2. For any assignment of numbers in [0,2]
to flip patterns averaging at least δ under fair flips,
[FairWidth.middle](FairWidth.lean) gives the lower bound

    tax = (δ/2) exp(−an − 2d√(n/δ))

on the actual average. Under fair flips the excess count has
second moment n. Dropping the high end costs at most δ/2 and
the actual to fair probability ratio on the rest is at least
the exponential in the display. Independence matters. At width
two give 00 half the probability and 01 and 10 a quarter each.
Both flip rates are a quarter, yet the indicator of 11 has
actual average zero and fair average a quarter.

[WidthBell](WidthBell.lean) averages the actual reader over the
chosen starting distribution at each fixed pattern. A uniform
pattern makes the reader face the very replacement it must detect.
[WidthTest](WidthTest.lean) instead uses the negative directions
of the noisy partial transpose. Choose them once for the average
output of a layer. Choosing them separately for each pattern
would let the test depend on which error occurred. The two wrong
sign contributions sum to at most twice the incoming negative
mass plus one. Fair flips fully dephase the memory, so their
average contribution is at least the incoming negative mass.
[WidthClock](WidthClock.lean) bounds the sum by telescoping that
mass through the actual protocol, including the controls.

Thus T times tax cannot exceed 1/2 − δ in either job.
[WidthLaw.lower](WidthLaw.lean) gives the finite floor by putting
x = ln(T)/a under the square root whenever n ≤ x. It uses the
positive part of ln((1/2−δ)/(δ/2)) so the floor also holds for
n > x. WidthLaw.together gives one odd width below
x − ln(1/2−δ)/a + 2 that works for both, including a circuit
using (T−1)(n−1) resets. The integer least widths therefore exist.
[WidthLimit.attained](WidthLimit.lean) identifies the least
feasible positive integer. WidthLimit.leading divides the two
finite bounds by x. The possible relative shortfall is bounded
by a constant divided by √(x/δ) plus a constant divided by x.
The possible excess is bounded by a constant divided by x.
Both tend to zero. The proof applies to each set of feasible
widths without assuming that success is monotone in width.

## A decision that changes

At p = δ = 1/4, take a million ticks. A single wire can be
described as getting a fair flip half the time and otherwise
being left alone. The probability all 21 wires get the fair
treatment in one layer is 2⁻²¹. A simultaneous wash breaks
entanglement and leaves Bell score at most half. Even assigning
perfect recovery to every run avoiding a wash gives an upper
bound above 3/4, since a million times 2⁻²¹ is less than half.
That test alone cannot exclude 21.

The common lower bound **does exclude 21**. Here 2√21 < 55/6,
so tax exceeds 3^(4/3)/2^24. A million such losses exceed a
quarter because 81 times 10^18 exceeds 2^66. The [integer
checks](../../tests/test_phase_width.py) also verify the printed
20 and 89 examples using two ways of counting the majority tail.
These bounds leave the exact finite optimum open. This comparison
is with one elementary test. Establishing priority against the
literature and independent reproduction remain separate jobs.

## Replay

From the repository root with the book's Lean toolchain installed

    (cd monograph/checks/lean && lake build ThieleBook.LastLayer)
    python3 research/frame/check_width.py
    python3 -m pytest -q tests/test_phase_width.py

The replay builds the research modules in a new directory and
checks each named axiom report against the expected list. It
includes the underlying alarm, encoder, noise, reset and decoder
constructions. The numerical tests exercise the assumptions and
the examples independently of the universal inequalities.
