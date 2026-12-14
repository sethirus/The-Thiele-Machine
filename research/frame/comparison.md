# What decision changes if we count the second loss?

Try to keep half a Bell pair for one tick per wire. Give every
memory wire an independent one-in-four chance of a sign flip on
each tick. Ask for a three-in-four chance of passing the final Bell
test. Can we rule this out even with pure initial storage and the
best choice of code?

Here's a comparison with the earlier estimate in this project.
At every size from **2¹⁰⁷⁷¹ wires** up, the old inequality leaves
one tick per wire possible on paper. The two-budget inequality
rules it out. That number is enormous. It is a sufficient threshold
from rounding the constants outwards. It says nothing about the
first size where the estimates part company.

## The same job on both sides

An isolated reference qubit stays out of the computation. A channel
encodes its partner into n qubits. Independent phase noise acts on
all n each tick. Between ticks any channel on the n qubits preserving
the uniform state is allowed. No outside notes come back later.
The final decoder can be any channel on those qubits. For the comparison
take a pure initial joint state. That makes the right side of the
earlier inequality as large as possible.
Both upper tests apply there. Increasing that entropy tightens the
earlier test, so the comparison below is specifically for a pure start.

With F = 3/4, put L = 1 − h₂(F). The [earlier last-layer test](../papers/sealed_dephasing.tex)
with (1 − 2p)² = 1/4 reads

    (3T + 1)L ≤ n + 1.

The actual L is (3/4) log₂ 3 − 1. Since 3³ < 2⁵, L < 1/4.
So even at T = n the test passes. Passing a necessary test supplies
no code.

## How large a gap can we exhibit?

Pick any integer r ≥ 0 and put k = 2ʳ. We will rule out even T ≥ n/k
when log₂ n ≥ 4627 + r + 6144k. For example, to rule out half a tick
per wire take r = 1 and log₂ n ≥ 16916.

Here are the constants, so that the size in this comparison is
checkable without a floating-point logarithm. In [the common estimate](synthesis.md#the-bell-and-the-box),
p = δ = 1/4. The [comparison price](Uniform.lean) uses s = 3/4 and
g = 5/9. Hence K = (3 + ln 4)·9/5 < 9, using ln 2 < 1. The
[finite clock](Joined.lean) has B = 32K/δ² < 4608,
2A = 2^(−B−18) and λ = 4p(1−p) = 3/4. Divide the clock by ln 2.
For T positive this implies the weaker inequality

    T (log₂ T − 4626) ≤ 6144 (n + 1).

If T ≥ n/k, the parentheses are at least 1 + 6144k. Multiplying
by T gives at least n/k + 6144n. But n/k ≥ 2^(4627 + 6144k) > 6144.
That contradicts the inequality, including equality at the threshold.

Try the [alarm clock](Alarm.lean) with the same error chance and a
budget of n bits. Each round must detect a fair replacement at least
half the time. The allowed expected number of false alarms is 1/4
over the entire run without replacements. The same K gives

    T (log₂ T − 1) ≤ 18 n.

Already at log₂ n ≥ 2 + r + 18k, T ≥ n/k would give a left side at
least n/k + 18n. The two jobs use different units for the loss.
The shared step is the bound on a test under biased flips from its
chance under fair flips, followed by adding the loss over time.
The comparison buys a decision in each model without identifying a
false alarm with a damaged qubit.

[Check the arithmetic](../../tests/test_clock_comparison.py).
The proof for all r is above. The checks also try one power of two
below each sufficient threshold to catch a lost factor or a misplaced
strict inequality. This compares two results of this project.
ADVANCE still requires dated primary sources and an independent check
of the strongest outside result in the same model.

## Can I buy one tick per wire by refilling the box?

Keep the same noise, test and width, and give me up to q resets of a
single wire per tick on average. Move the deliveries around however
you like. The [earlier estimate for supplied bits](../papers/sealed_dephasing.tex)
requires at least 3TL − (n+1) resets. At T = n it asks for none,
since L < 1/4. Compare this with [the second bill](Refill.lean).
If the total number of resets r is at most qT, then

    T (log₂ T − 4626) ≤ 6144 (n + 1 + r).

At T = n this fails as soon as log₂ n ≥ 10771 + 6144q. Indeed it
would require n ≤ 6144. For a whole number q ≥ 0, the comparison
can be made on adjacent powers of two. At exponent 10770 + 6144q
and r = qn the rounded test still has slack 6144. Raising that
exponent by one makes its slack 6144 − n. This rules out every
fixed refill rate at large enough sizes. The number is a sufficient
cutoff from a deliberately loose bound.

What if I can replace as many wires as I please? The other bill
still requires log₂ T ≤ 4626 + 6144(n+1). Spending more on resets
cannot remove that condition. In the voting construction, increasing
the live width by one can save one reset while a note still needs
somewhere to go. Once every note fits, more places save nothing.
That last exchange rate describes this construction. No proof here
says one reset has the same value as one wire for every code.

## Would the reservoir result settle this already?

Imagine writing a zero or a one on a single wire. A phase flip leaves
either of those two messages perfectly readable. Try sending half of
a Bell pair instead. A flip now exchanges the two signs of the pair.
Both halves read the same as before if tested separately. The joint
test can tell the signs apart. This is why the choice of what has
to come back matters even before we count supplies.

On December 14, 2026 the [October 19 author manuscript](https://github.com/eybmits/fresh-qubits-memory/blob/73149301941d5360559a3500ff463dbea66ef561/paper/memory_limits_prl_2026-10-19-concise.pdf)
by Baumann, Stein and Linnhoff-Popien matched the PDF digest in the
[source record](../papers/source-check.md). The relevant comparison is
with their Theorem 1 and supplement VI.E.

| Question | Reservoir, equations (1)–(4) | Rows 91d and 91e |
| --- | --- | --- |
| What must survive? | A detectable difference between input histories that agree on their recent inputs, measured by trace distance after the initial state has washed out | Enough of an initial Bell pair to pass a joint test with a protected reference with probability strictly above half |
| What happens each tick? | Local depolarization, including a chance to replace the entire state of a wire by the uniform state | Independent phase flips, which leave both basis messages intact |
| What gets counted? | A fresh input register of k qubits each step, no external classical feedback | The initial n memory wires and, in 91e, a total allowance of r single-wire resets whose dates can differ |
| What follows? | At fixed noise and a fixed tolerance in the range of both bounds, optimal depth grows exponentially in k | In the sealed box, lifetime has order n/ln n. With resets, T rounds require order ln T live wires and order T ln T places counting refills, up to fixed factors |

The supplement gives the single-wire counterexample above for a
classical message under pure dephasing. So the depolarizing bound
cannot simply be applied to this box. Conversely, putting r = kT in
our bound leaves n on the bill. It would be wrong to strike it off
and claim a bound independent of the initial supply.

### Comparisons still to check

Supplement VIII.B points to three different questions. Its reference
22 is Ben-Or, Gottesman and Hassidim on the sealed box. Reference 26
is Fawzi, Müller-Hermes and Shayeghi on width in fault-tolerant
simulation (ITCS 2022, article 68). Reference 27 is Nelson, Rajakumar
and Gullans on circuits restricted to Clifford gates (CCC 2026,
article 38). For the latter two, check the allowed input states,
gate restrictions, error criterion and fresh supply against 91e
and 91f before inferring an improvement in width or duration.

The primary downloads from arXiv and Dagstuhl returned HTTP 403 on
December 14. These three entries are leads from the reservoir paper.
This comparison excludes one proposed identification of models.
It leaves the strongest prior bound for the same experiment and the
independent check of an advance open.

## Do we have to keep a second bit safe to ask the question?

Suppose the trip is fixed. Pick one of the six preparations on
[the page](../../monograph/six_returns.tex) uniformly, without telling
the memory which one. Send it alone. Let a be the probability that
the returned bit passes the test for what we sent. Let b be the Bell
score for the same trip. These scores use probabilities, or squared
overlaps for pure states. A convention taking a square root needs a
conversion before comparing thresholds.

| Promise | Necessary or sufficient condition |
| --- | --- |
| Mean a at least f | Exactly b at least (3f − 1)/2 |
| Every pure input scores at least f | Requires b at least (3f − 1)/2 |
| Every pure input scores at least f | Guaranteed by b at least (1 + f)/2 |

For example, a mean of 90% requires 85% on the pair. To guarantee
90% even on the worst input, 95% on the pair suffices. Use two
applications of the sealed theorem. The higher target supplies a
construction and the lower target rules out longer lifetimes.
Neither conversion spends an extra wire or a reset in the box.

What could go wrong? If the tester names the input first, the box
can throw it away and make a new one from the name. Six separate
boxes could score 100% on their assigned inputs while each scores
25% on the pair. The [direct checks](../../tests/test_six_returns.py)
use this example, replacement after measurement, rotations and
channels that lose information. The proof applies to one channel
throughout. It compares ideal probabilities. A finite sample does
not by itself determine any of them exactly.

This is a use of the familiar relation between average gate
fidelity and entanglement fidelity. The proof sums six projectors
explicitly. A lead for the background is M. A. Nielsen,
[A simple formula for the average gate fidelity of a quantum
dynamical operation](https://arxiv.org/abs/quant-ph/0205035).
The preprint request returned HTTP 403 on December 14. No priority
claim is made for the identity. For the original storage question
we still need to compare the allowed gates, timing of noise, error
test, and uniformity of the code over inputs. Simulating an entire
computation or certifying every intermediate output would add
requirements to the final storage test.

## Can we see a difference with three wires?

Try two ticks with the same noise, pure start and target of three quarters.
The earlier test allows the attempt, since its left side is 7L < 7/4 and
the right side is 4. The [short-run proof](duration.md#when-even-and-odd-give-the-exact-answer)
rules it out even if we allow fresh zeros during repair. Only the three
wires can carry information between noise layers. A majority goes wrong
with probability 5/32, so the best score is

    (27/32)² + (5/32)² = 377/512 < 384/512.

That leaves a shortfall of exactly 7/512. The upper bound applies to
the sealed case too. Attaining the displayed optimum with the voting
construction uses two resets. We make no claim here that a sealed
machine can attain it.
