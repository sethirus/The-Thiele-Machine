# Which way can we go?

Suppose I tell you that the watchman can do his job with twelve
places across. You haven't seen the cards and you don't know his
rule. Can you build a memory for half a pair with the same twelve
places? With free clearing between rounds, yes. Start by putting
your thumb over one place.

## Claim

Use the [two experiments](width.md) at the same fixed width n ≥ 1,
time T ≥ 1 and independent flip chance 0 < p < 1/2. Let L be the
largest odd number no greater than n. Write q for the chance of
more than L/2 changes on L wires. Allow arbitrary card preparation
and arbitrary randomized response, even a different choice each
day, with detection probability at least half each day under
uniform substitution. The minimum expected number of false alarms
is exactly Tq.

There is a local quantum protocol at width n with decoded Bell score
at least 1−Tq. So the existence of **any** reader meeting a total
allowance of 1/2−δ implies the existence of a memory meeting a
target 1/2+δ at that same width and time. The memory may use up to
(T−1)(L−1) resets. The [finite comparison](mask_budget.md) at one
million rounds, n = 87 and p = δ = 1/4 rules out the reverse
implication. The experiments have different return tests. We
cannot use the watchman's lower bound as a lower bound for the pair.

## Why a thumb is enough

Start a card at zero and ring if the first L places have a majority
of ones. Under fair replacement, opposite strings pair off and
exactly one of each pair rings. Under real flips the chance is q.
If n is even, the only time ignoring the last place could change
the choice of which side is larger is a tie across all n places.

Now give me any other watchman. On each pattern m of flips let
f(m) be the chance of ringing, averaging over his own coins and his
starting card. Under fair flips U, every starting card becomes
uniform. So the fair average of f is at least half. Let g be the
zero-card rule above, applied to the pattern itself.

Under real flips P a pattern with k changes has P/U equal to
2^n p^k (1−p)^(n−k). Each additional change multiplies this ratio
by p/(1−p), strictly less than one. At the middle, allowing a
half-integer for this **comparison only**, its value is
s = (2√(p(1−p)))^n. If g is one then k ≥ n/2, so P−sU ≤ 0
and f−g ≤ 0. If g is zero then k ≤ n/2 and both differences
are nonnegative. At equality even the cleverest tie rule has no
advantage because the first difference vanishes. Thus

    sum P(f−g) ≥ s sum U(f−g) ≥ 0.

The first inequality sums the products just checked, the second
uses exact half detection for g. This costs every reader at least
q on that day. Add over the days. This is the likelihood-ratio
test argument of Neyman and Pearson. Its relevance here is the
reduction from the whole randomized card experiment and what
we can build from the resulting number.

## Where the memory comes from

Use the coherent repetition code on L positions. If n is even
the one spare can simply wait at zero through the sign noise.
A losing majority exchanges the two logical values.
Opposite received words have the same note of minority positions.
So in a fixed row the note factors from the logical state, even
with the reference attached. Wipe the L−1 note wires and encode
again between rounds. At the end discard the last note. On every
run with no bad majority the pair returns intact. A union bound
costs at most Tq. The stated reset budget also follows directly
from RefillRun.finite, since

    1+T(L−1) ≤ n+(T−1)(L−1).

A detector at a different width each day, a different detection
threshold, a decoder supplied with the flip pattern or a sealed
memory without resets would change the proof obligations. No
assertion about those modified problems follows here.

## How to check it

[DropLast](DropLast.lean) sums over the ignored coordinate for
an even width. [CardExact](CardExact.lean) takes the same
minimum of two row weights as in [MaskCap](MaskCap.lean).
For a ringing row that minimum is P. For a silent row it is
s U. So the common weight is q+s/2 and the lower bound on the
alarm chance is q exactly. [ReaderMemory](ReaderMemory.lean)
proves the criterion for the whole schedule and applies
[RefillRun.finite](RefillRun.lean). [Bill.least](Bill.lean) gives
the attaining schedule and the lower bound for every other one.
[MaskCards.strict](MaskCards.lean)
refutes the converse at 87 places over a million rounds.
The [finite inequalities](mask_budget.md) account for the
resets and the detection requirement. To check both from source

    (cd monograph/checks/lean && lake build ThieleBook.LastLayer)
    python3 research/frame/check_card_to_pair.py
    python3 -m pytest --strict-backends --require-passes -q tests/test_card_to_pair.py tests/test_mask_budget.py
