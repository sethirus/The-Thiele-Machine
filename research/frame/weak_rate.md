# What did the reservoir paper leave open?

The authors ask a more specific question than the one on page 5.
On [supplement page S9, PDF page 15](https://github.com/eybmits/fresh-qubits-memory/blob/13d9a4507259b29a0e23c5a598910e5831e6f4f0/paper/memory_limits_prl_2026-12-12-v2.pdf#page=15)
Baumann, Stein and Linnhoff-Popien write “Whether the optimal rate
equals Λ(q²) is open.” The date on the first page is December 11, 2026.
The authors already give the series and a device approaching it from
below. The question is whether *any other device could do better*.

On December 17 the authors' v2 branch still pointed to 13d9a450.
The PDF matched the [recorded digest](collective_rate.md#source-and-comparison).
This establishes what that draft asks. Independent review of the proposed
answer and comparison with subsequent work remain open under ADVANCE.

## Same question, same order of limits

At fixed retention 0 < q < 1 and tolerance 0 < ε < 1, maximize echo
depth W over all finite working widths, encodings and fixed unitaries
with k input wires. A step replaces that port, applies the unitary,
then independently depolarizes every wire. Depth is the first common
suffix length for which **every** pair of histories gives half trace
distance at most ε. A witness of depth W > 0 can still separate two
histories after W−1 common inputs. The signal is a difference between
two pasts. Preserving unknown entanglement is a different task.

[CollectiveOptimum](CollectiveOptimum.lean) defines the two histories,
their common preparations, the first passing length and the maximum
over machines. [CollectiveTrial.rates](CollectiveTrial.lean) takes
the limit of log₂ W divided by k. Its first statement allows arbitrary
finite working width. Its second fixes the smallest odd working width
at least k². The proposed answer for both is

    Λ(a) = Σ over j ≥ 1 of aʲ/(1−aʲ),     a = q².

The [shared proof](collective_rate.md#which-shared-theorem-is-doing-the-work)
limits how often a surviving signal can pass another block of noise.
The cost of a delivery depends on how long ago it arrived. Summing
the age-dependent costs gives the upper coefficient. A separate physical
construction is needed to attain it. That is where the authors' device
enters the proof. The four defining rules supply neither the noise
inequality nor the construction.

## Taking the weak noise limit afterwards

Write x = 1−a. For each fixed x in (0,1), [WeakRate.bounds](WeakRate.lean)
gives

    ln(1/x) ≤ x Λ(1−x) ≤ (1−x)(1 + ln(1/x)).

To check it by hand let tⱼ = aʲ/(1−aʲ) and
Dⱼ = ln(1−aʲ). Apply ln u ≤ u−1 to the ratio of successive
denominators and to its reciprocal. This gives

    x tⱼ₊₁ / a ≤ Dⱼ₊₁ − Dⱼ ≤ x tⱼ.

Sum from j = 1. The logarithms telescope to −ln x in the limit.
The left sum omits t₁ = a/x. Restoring it gives the upper bound above.
The series converges by comparison with aʲ/x. Dividing by ln(1/x)
and squeezing proves WeakRate.weak.

[EchoLimits.both](EchoLimits.lean) takes the limit of the actual optimal
depth rates in 91s and 91t. For each fixed x strictly between zero and
one, choose retention q = √(1−x). First let k grow at this q and at
a fixed tolerance strictly between zero and one. Both optima converge
to the same series, even when working width is restricted to the
smallest odd number at least k². Only then let x decrease to zero.
The leading growth of each limiting coefficient is ln(1/x)/x.
What choice does the sharper ceiling rule out? Suppose q = 0.9. Could
a different arrangement, perhaps entangling more working wires, reach
a limiting rate of 15? Equation (3) of the December draft allows a
rate that high. The proposed upper bound excludes it. The construction
in that draft already gave the lower rate. The advance under review
is ruling out **every** higher rate under the same supply rules.

## How much room did the earlier bound leave?

[EchoLimits.strict](EchoLimits.lean) compares the two optimal rates
with the coefficient from equation (3) for every 0 < x < 1. For the
j-th term replace 1−aʲ by 1−a in the denominator. This increases the
second term strictly, decreases none and gives the geometric sum
a/x². [EchoLimits.unbounded](EchoLimits.lean) shows why no fixed factor
describes the difference throughout the weak noise range. With R
either limiting rate, write

    (a/x²) / R = [a / (x R / (−ln x))] · 1 / [x (−ln x)].

The first bracket tends to one. The second denominator tends to zero
from above. Both comparisons concern the exponential rate in k. They
give no finite-k lifetime by themselves and do not let q depend on k.

| Retention q | Earlier upper coefficient | Optimal coefficient | Earlier divided by optimal |
|---|---:|---:|---:|
| 0.50 | 0.444–0.445 | 0.421–0.422 | 1.05–1.06 |
| 0.90 | 22.43–22.44 | 10.37–10.38 | 2.16–2.17 |
| 0.99 | 2474–2475 | 223–224 | 11.08–11.09 |
| 0.999 | 249749–249750 | 3389–3400 | 73.4–73.7 |

The [rational checks](../../tests/test_weak_rate.py) enclose each
column using 1,024 terms and a geometric bound on the omitted tail.
The last column compares two ceilings on what any device can achieve.
It gives no speedup for a particular device.

The Lean replay checks that the proof uses both sides of the optimum,
the device construction and the shared inequality
[TwoBudgets.logarithmic](TwoBudgets.lean) through
[BackwardsRead.blocks](BackwardsRead.lean). It rejects a missing
dependency even if a file with that name was imported. The
[comparison with the paper](collective_rate.md) still requires
independent review.

Run `python research/frame/check_weak_rate.py --online` to check the
source and the two Lean statements. Use `--pdf PATH` for an offline
copy or omit both options for the mathematical calculation alone.
Run `python research/frame/check_read.py` for the 91s and 91t proofs
and their two successive limits. Use
`python -m pytest -q tests/test_weak_rate.py` for the comparison checks. No historical claim is made for the series estimate.

## What does this change for five incoming wires?

On [S9 of the same draft](https://github.com/eybmits/fresh-qubits-memory/blob/13d9a4507259b29a0e23c5a598910e5831e6f4f0/paper/memory_limits_prl_2026-12-12-v2.pdf#page=15)
the authors report an upper bound of about 2^245 steps at k = 5,
q = 0.9 and ε = 0.01. Here is a finite comparison at exactly those
values. It uses no limit in the number of incoming wires.

We can recover their earlier number without relying on the rounding
on S9. With b = 5 and a = q², ba ≥ 2(1−a). Equation S16 gives
Γ = a(b/(1−a) + 2 + 2q√(2b/(1−a))). Squaring rational endpoints
puts √Γ between 5.7890 and 5.7891. Thus

    242.58 < log₂(1/δ) = (1+√Γ)²/(1−a) < 242.60.

Proposition S7(c) bounds half the trace distance by exp(−δL).
The resulting sufficient horizon ⌈ln(100)/δ⌉ lies between 2^244
and 2^246 since 4 < ln(100) < 5. These are bounds on that *estimate*.
They give no lower bound on how long a real device lasts.

[FiveWires.device](FiveWires.lean) gives **W ≤ 2^95** for every
finite working width. If two histories agree on their last 2^95
inputs, the half trace distance between the resulting echo states
is at most 0.01. This bounds what *any* reader could still distinguish.
The draft also describes a device lasting at least 1.1 million steps.
A large gap remains between the example and the new ceiling.

To see the arithmetic, suppose a difference above 0.01 survives
2^95 common inputs. Divide those inputs into J = 2^91 blocks of 16.
Take a = 81/100, p = 1/18 and bⱼ = aʲ/(1−p−aʲ) for j from 1 to 16.
The bound on the past at each block start in bits is
5·2a/(1−a) = 810/19. This costs something even in the first block.
The [block estimate](backwards_read.md#paying-once-per-delivery)
with the improved starting bound in ReadWindow gives

    log₂ J ≤ log₂ 100 + 18 + 5 Σ bⱼ + b₁₆ (810/19 + 2 log₂ 200).

Since 100³ < 2²⁰, the first two terms sum to at most 20/3 + 18.
The last two together come to less than 66 even after replacing
2 log₂ 200 by 46/3. The total is strictly below 91, a contradiction.
[The arithmetic test](../../tests/test_weak_rate.py) uses fractions
and checks that this calculation alone would allow J = 2^90.

The Lean replay follows the proof from the device through the
two actual histories, ReadWindow.total and BackwardsRead.blocks to
TwoBudgets.logarithmic. Run `python research/frame/check_read.py`
to rebuild that chain. The draft supplies the earlier estimate.
This calculation supplies a stricter upper bound, leaving the exact
five-wire optimum and independent comparison open.
