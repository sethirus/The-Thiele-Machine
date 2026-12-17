# Put the question through the box backwards

A second argument for RESERVOIR-READ. Start with the
[same model](reservoir_limit.md#the-claim-and-the-units). Here is the
difference from the [entropy calculation](signed_reserve.md). A new
delivery gets one coefficient if the reader is just about to look,
a smaller one if the reader has to wait. We can put numbers on those
coefficients by asking what today's decision would have looked like
yesterday.

The base-two ceiling on the exponent of depth per fresh wire is

    limsup log₂ W(q,k,ε)/k ≤ Σ_{j≥1} a^j/(1−a^j),     a = q².           (7)

It is strictly smaller than a/(1−a)² for every 0 < q < 1. Replace
each denominator by 1−a to see this, with strict inequality from
the second term on. At fixed retention and tolerance this still
leaves a gap above [the two-age vote](two_ages.md). The December
collective construction reaches the series. See [the matched
comparison and its remaining checks](collective_rate.md). The proof uses
the forward smoothing inequality (S3) of the October paper.
[The two-way derivation](../../monograph/noisy_dial.tex) now gives
both this estimate and (8) from the same entropy inequality. The [forward proof](#carry-the-two-signs-forward) now checks (7)
on actual histories. Priority remains open.

## A ruler for tests

Use normalized trace τ on the full box. A yes-or-no test is a matrix
E between zero and the identity. On a scaled density matrix G with
τG=1 it says yes with probability τ GE. To start, make E positive
definite. For a real u other than zero set

    Lᵤ(E) = ln(τ E^u)/u,         L₀(E) = τ ln E.

A negative u makes this sensitive to tiny eigenvalues. That's useful
when we're trying to rule out a test that makes *almost no mistakes*.

A tick run backwards takes E to the test whose yes probability on
any earlier state equals the probability for E on its image. First
apply the same noise (self-adjoint for this pairing). Conjugate by
the inverse unitary. Finally average over the fixed preparation of
the new wires and tensor the result with the identity on the old
wires that were discarded. These maps preserve the identity, hence
a positive lower bound survives.

**Noise.** For 0 < p < 1, start at u=p and after j inverse steps
use uⱼ=1−(1−p)/a^j. The following inequality also holds when the
starting u is negative. For one layer of noise N of retention q,

    L_{1−(1−u)/a}(N E) ≥ Lᵤ(E)      for u < 1.                       (8)

To see this, use the generator L from
[the entropy proof](signed_reserve.md#why-entropy-contracts-by-a).
It gives Ent(F²) ≤ 2 τ F L(F) for positive F by scaling, where
Ent(Y)=τ Y ln Y−(τ Y) ln(τ Y). Put X=exp(−tL)E and
v=1−(1−u)exp(2t). For v nonzero, differentiation gives

    (τ X^v) d Lᵥ(X)/dt =
        −2(1−v) Ent(X^v)/v² − τ X^(v−1) L(X).

The trace derivative follows as before, using smooth functions on
the fixed compact positive spectral interval. To see the sign, for
x>y>0 apply Cauchy–Schwarz to the integral of z^(v/2−1) from y to x:

    (x−y)(y^(v−1)−x^(v−1)) ≥ 4(1−v)(x^(v/2)−y^(v/2))²/v².

The same inequality holds when x and y are exchanged, or equal.
Use the Pauli conjugation sum from the entropy proof to get

    −τ X^(v−1) L(X) ≥ 4(1−v) τ X^(v/2) L(X^(v/2))/v²
                     ≥ 2(1−v) Ent(X^v)/v².

Thus the derivative is nonnegative on both sides of v=0.
The scalar expansion x^v=1+v ln x+O(v²) is uniform on that
spectral interval. It proves continuity at the crossing. Take
t=−ln q to get (8).

**What is checked in (8).** [The dial argument](../../monograph/crossing.tex)
and [Crossing.backwards](Crossing.lean) allow any positive continuous
spectrum, without differentiating individual eigenvalues. Put
m = τ X^v, K = τ X^v ln X. The two inputs to verify for the channel are
m′ = v′ K + v J and Ent(X^v) ≤ 2 E, where J = −τ X^(v−1) L(X) and
E = τ X^(v/2) L(X^(v/2)). For each wire and Pauli conjugation U
use weights |Uᵢⱼ|²/(8N) in the instantaneous eigenbasis of X in
dimension N, added over the wires and their four conjugations. This
is the factor 1/(2N) from symmetrization times 1/4 for the average.
Putting v at zero requires neither input at the crossing itself.
[Row 91o](noisy_dial.md) now derives the matrix path and both
comparisons, including the crossing, on every positive number of wires.

**Delivery.** Conjugation changes no eigenvalues. For the remaining
step let F be the incoming test, m=2^k the dimension being refreshed
and R the backwards preparation map. For v<0,

    τ (R F)^v ≤ m τ F^v,   Lᵥ(R F) ≥ Lᵥ(F) − (ln m)/|v|.             (9)

Indeed take an eigenbasis of the prepared state with probabilities
wᵢ and an eigenbasis of the averaged test on the retained wires.
For each vector j in the second basis the eigenvalue is the average
of the diagonal entries F_{ij,ij} with weights wᵢ. By scalar
convexity of x^v, first for this average and then for each diagonal
entry expressed in an eigenbasis of F, its vth power is at most
Σᵢ wᵢ (F^v)_{ij,ij}. Drop wᵢ ≤ 1 and sum over j. The identity
factor in R F repeats each eigenvalue m times. Division by the
common dimension gives (9). No operator convexity for negative
powers is assumed.

## A whole block

Take 0 < p < 1−a. Then all uⱼ for j≥1 are negative. Set

    bⱼ = 1/|uⱼ| = a^j/(1−p−a^j).

Consider l consecutive common steps, l≥1. Count their supplies cⱼ
in nats from the end, so c₁ is the last delivery. Let d and e be
the distances at the start and finish. Assume e > ε. Consider the
two normalized signs of the starting difference as in the
[previous calculation](signed_reserve.md#one-tick). They start
perfectly distinguishable and finish at distance e/d by linearity.
The best test has two error effects adding to I. Their two errors
sum to 1−e/d by the positive-part calculation in the first proof.
Pick the effect E with τ E≥1/2 and the corresponding starting sign G.

For E possibly singular apply the calculation to E+δI. Its initial
Lₚ is at least −ln(2)/p since E^p ≥ E. Equations (8) and (9)
give a test F pulled back to the block start with

    L_{u_l}(F) ≥ −ln(2)/p − Σⱼ bⱼ cⱼ.

In an eigenbasis of F let gᵢ be the diagonal entries of G and xᵢ
the eigenvalues of F. The gᵢ have mean one. Convexity of x ln x
shows their mean gᵢ ln gᵢ is at most D(G). Jensen with weights
gᵢ divided by the dimension gives, for v<0,

    ln(τ F^v) ≥ mean of gᵢ ln(xᵢ^v/gᵢ)
               ≥ v ln(τ G F) − D(G).

Omit zero weights in the first mean, which can only reduce the sum
inside the logarithm on the left. Rearranging gives
ln(τ G F) ≥ Lᵥ(F) − D(G)/|v|. Let δ tend to zero. Pullback of
δI adds just δ to the error. With h the larger starting deficit
of the two signs, multiply the resulting lower bound by d ≥ ε:

    d−e ≥ A exp(−Σⱼ bⱼ cⱼ − b_l h),     A = ε 2^(−1/p).             (10)

## Paying once per delivery

Divide a still separating suffix into J≥1 complete blocks of length l
and a possibly empty tail. For block i call Σⱼ bⱼ cⱼ + b_l h its
allowance wᵢ. Use half the distance at the start of each block
as mass, with the final value taken just after the last full block.
Take the remaining sum of these allowances as reserve. Then (10)
is exactly the step premise of
[TwoBudgets.logarithmic](TwoBudgets.lean), with A/2 and B=1.
So J ln(AJ) ≤ Σᵢ wᵢ. No delivery in a full block occurs twice.

Now suppose the whole history receives at most k new wires per tick.
The echo bound from the entropy proof applies at **every** block start,
so h ≤ (a k ln 2+1)/((1−a)ε). Thus

    log₂ J ≤ log₂(1/ε) + 1/p + k Σ_{j=1}^l bⱼ
             + b_l (a k + 1/ln 2)/((1−a)ε).

A separating suffix has length below (J+1)l. The case J=0 is
already shorter than l. Hold p and l fixed and take the upper limit
of log₂ depth divided by k. The coefficient is bounded above by
Σ_{j=1}^l bⱼ + b_l a/((1−a)ε). Let l grow. The last term tends to
zero, and bⱼ ≤ a^j/(1−p−a) gives convergence. Finally let p decrease
to zero, using the summable bound 2a^j/(1−a) for p ≤ (1−a)/2.
This proves (7) uniformly over finite widths.

[BlockRate](BlockRate.lean) checks the limiting argument in a different
order. Fix a target strictly above the series. At p=0 first select a
finite length l whose partial sum plus the last weight times
R = a/((1−a)ε) is below the target. Such a length exists since the
series converges and its terms tend to zero. Only a finite sum remains,
continuous at zero because every denominator is positive there.
Choose a strictly positive p small enough to keep the strict gap.
No test runs at p=0.

For this fixed pair, **counted** takes the loss and summed allowance
premises and derives the bound on log₂ J. **uniform** covers J=0
by W ≤ l. For J positive it uses W ≤ 2Jl and absorbs the constant
overhead by choosing k sufficiently large. The entropy route still needs a checked
starting deficit. The forward proof below supplies the premises
using the square bound instead. Run **python3 research/frame/check_reservoir.py**
to replay the scalar calculation.

For q=1/2, k=64, ε=1/4, take p=1/6 and l=4. Then
b₁ through b₄ are 3/7, 3/37, 3/157 and 3/637. Even the coarse
h ≤ 92 from the preceding proof suffices. A suffix of length
2^45 above tolerance would give J=2^43 and

    43 ≤ 8 + 64(3/7 + 3/37 + 3/157 + 3/637) + 138(3/637) < 43.

The ceiling is now 2^45. [WireBounds](WireBounds.lean)
checks (8). The comparison with the primary literature on reverse
hypercontractivity remains open. The estimate concerns the
same fresh-wire model throughout. It says nothing by itself about
the best possible circuit or about physical heat.

[BackwardsRead.lean](BackwardsRead.lean) checks adding layer costs,
the weight formula and its geometric bound, the passage from block
losses to the shared theorem and the rational comparison. The
[four-step tests](../../tests/test_reservoir_limit.py) apply an actual
sequence of three-wire channels to a state and pull a final test
back through the same sequence. They check the intermediate bounds
and agreement of the probabilities on those instances.

## The sharp delivery cost for a mixed preparation

The earlier proof of (9) deliberately threw away the weights. That can
matter as much as replacing a known blank by a fair coin. For this step
alone we can do the optimization exactly, independently of the noise
claims. See [the lamp calculation in both editions](../../monograph/mixed_delivery.tex),
ledger 91m. The calculation is a weighted Hölder inequality.

Let the independent preparation have m eigenvalues wᵢ, including zeros,
with sum one. Use a positive definite test. Put b = −1/v > 0, s = 1+b
and A = Σ wᵢ^(1/s). For the input and output of the backwards delivery,

    Lᵥ(R F) ≥ Lᵥ(F) − [b ln m − (1+b) ln A].                        (9a)

The bracket is the least uniform allowance. In the notation of (9)
it is b times the difference between ln m and the Rényi entropy of
order 1/(1+b). The power sum A multiplies on products, so independent
parcels have additive allowances. A fair preparation has A = m^(1−1/s)
and costs zero. A pure preparation has A = 1 and recovers the old b ln m.
For example, a lamp with chances 1/3 and 1 has harmonic mean 1/2.
A nine-in-ten chance of the first face gives 2/5, the smallest possible
ratio 4/5 times the original score.

[MixedBasis](MixedBasis.lean) checks the unitary change of basis,
diagonal averages and the log bound. [MixedPort](MixedPort.lean)
checks the least possible constant in the equivalent power-sum
inequality, including the restriction to lamps bounded by one. Its
parameter p denotes the s here. In particular the zero-weight
coordinates may be approached by positive values. Taking a negative
power of zero would be invalid. A nontrivial retained system can
repeat the same diagonal example on every retained basis state.
The basis choice and the reduction to eigenvalues are written out in
the editions. The formal result accepts the eigenvalues and change
of basis as its inputs. Run `python3 research/frame/check_mixed.py`
to rebuild just these two files. The independent matrix checks contract
the original complex matrices without supplying a diagonal state.

Independence from the retained system matters. Give each coin a fair
marginal but always set them equal. Let a lamp give chance 1 on unequal
faces and 1/20 on equal faces. The actual chance is 1/20, below the
four-place harmonic mean 2/21. An independent fair preparation
would give 21/40 on either retained face. A marginal alone does
not specify the preparation channel.

## What changes for the 64 incoming wires?

The alternative proof below uses the same prices. Keep the same retention, tolerance, four ages and
64 incoming wires. Change the common deliveries within the suffix
to 64 independent copies of the nine-in-ten coin at each tick.
The previous worst-case allowance on earlier histories still applies.

For b = 3/d the single-wire cost from (9a), now in bits, is

    [3 − (d+3) log₂ A] / d,
    A = (9/10)^(d/(d+3)) + (1/10)^(d/(d+3)).

The integers below give strict upper bounds u/1000 on this cost.

| d | x | y | B | u |
|---:|---:|---:|---:|---:|
| 7 | 928901 | 199526 | 33476 | 180 |
| 37 | 907140 | 118850 | 27907 | 42 |
| 157 | 901779 | 104411 | 26841 | 11 |
| 637 | 900444 | 101085 | 26586 | 3 |

To check each row, raise x/10⁶ and y/10⁶ to power d+3. They fall
below (9/10)^d and (1/10)^d respectively, proving A > (x+y)/10⁶.
The latter raised to d+3 exceeds B/10⁴, and (B/10⁴)^1000 exceeds
2^(3000−ud). These comparisons use integers alone.
[The exact replay](../../tests/test_mixed_delivery.py) checks all four.

If a length 2^26 still separated, J would be 2^24. Substitution
in the block argument would give

    24 ≤ 8 + 64(180+42+11+3)/1000 + 138(3/637) < 24.

Thus (8) and the stated history estimate would rule out 2^26
on this input supply, where the pure-wire allowance only ruled out
2^45. This compares bounds on the same mixed deliveries. It makes
no comparison between actual optimal lifetimes. Sharpness for one
delivery need not persist through the intervening noise and unitaries.

## Carry the two signs forward

There is a second way to finish (7). Imagine two photographs going
through the same succession of washes. We can follow the reader's
question back through the washes, as above. We can also send the
parts on which the photographs differ forward. The latter route
uses the square bound from [91p](reservoir_limit.md). It proves
the block ceiling independently of the separate entropy estimate.

Write |Z|ᵣ for (τ Z^r)^(1/r) on positive matrices. At a delivery
with j washes still to come, including today's, use

    rⱼ = 1−a^j/(1−p),        (1−rⱼ)/rⱼ = bⱼ.

These powers lie strictly between zero and one. The earliest delivery
in a block of length l uses r_l. The last uses r₁.

**One delivery.** Replace a part of dimension m by a state D independent
of the retained part, and allow a unitary on the result. Let Z be the
old positive matrix and Y its partial trace over the part removed.
Use a product basis with the retained part in an eigenbasis of Y.
The m old diagonal entries above each retained coordinate sum to
the corresponding eigenvalue y of Y. By concavity, their r-th powers
sum to at most m^(1−r) y^r. Each diagonal entry is also a weighted
mean of the eigenvalues of Z. The weights are squared overlaps of
basis vectors and add to one in each row and column. A second use of
concavity therefore gives

    Tr Z^r ≤ sum of r-th powers of the diagonal ≤ m^(1−r) Tr Y^r.

The eigenvalues of D ⊗ Y are the pairwise products. Unitary conjugation
and relabelling preserve them. The old and new box have the same
dimension. Taking normalized traces and roots gives, for delivery P,

    |P Z|ᵣ ≥ exp(−c) |Z|ᵣ,
    c = ((1−r)/r) ln m − (ln Tr D^r)/r.

This is (9a), including singular D. It costs at most bⱼ k ln 2
when m ≤ 2^k since Tr D^r ≥ Tr D = 1. A uniform replacement has
cost zero. [ReadDiscard](ReadDiscard.lean) and [ReadPrice](ReadPrice.lean)
check both the inequality and its conversion to this price.

**One block.** For j>1 the power after the wash is
1−(1−rⱼ)/a = r_{j−1}. Apply the reverse noise inequality to the
positive matrix at each such wash. At the last wash use the two-test
inequality with powers r₁ and p. Its condition holds with equality,
(1−r₁)(1−p)=a. Thus for the block map N, any positive starting matrix
G and positive final test E,

    τ E N(G) ≥ |E|ₚ |G|_{r_l} exp(−Σ cⱼ).

[ReadPair](ReadPair.lean) proves this for every positive block length.
The positive-matrix inequalities extend to zero eigenvalues by continuity.

Let X be the scaled difference at the block start, d = τ |X| ≥ ε,
and e the final distance. Since τ X = 0, its positive and negative
parts each have mean d/2. Turn each into a state of mean one by
multiplying by 2/d. The best final test for these states has total
error 1−e/d, by taking the positive eigenspace of N(X). Choose the
error effect E of larger normalized trace and its corresponding starting
state G. Then τ E^p ≥ τ E ≥ 1/2. For r = r_l, Jensen on the eigenvalues
g of G with weights g divided by the dimension gives

    τ G^r ≥ (τ G²)^(r−1),        |G|ᵣ ≥ (τ G²)^(−b_l).

Here the function is x^(r−1) on positive x. Zero eigenvalues have
zero weight. If τ X² ≤ exp(w), then τ G² ≤ 4 exp(w)/ε².
Multiplying this one error by d gives the checked version of (10),

    d−e ≥ ε 2^(−1/p) exp(−Σ cⱼ − b_l [w−2 ln(ε/2)]).

[ReadBlock](ReadBlock.lean) includes the choice of final test. No
measurement is made between deliveries.

**Many blocks.** Take θ = 2a/(1+a), w = θ k ln 2/(1−θ).
The earlier histories satisfy this square bound by 91p. Each common
step preserves it since the new log square is at most θ(w+k ln 2)=w
whenever the signal survives. Trace distance cannot increase, so a
final distance above ε suffices at every block start. For J positive
complete blocks the losses sum to at most one. Convexity of exp gives

    ln(ε 2^(−1/p) J) ≤ mean over blocks of (Σ cⱼ + b_l [w−2 ln(ε/2)]).

[ReadWindow](ReadWindow.lean) allows the cost to vary at each step.
For arbitrary preparations the coefficient of k in the resulting
bound on log₂ J is Σ bⱼ + b_l θ/(1−θ). The remainder depends only
on q, ε, l and p. If T common steps fit, T+1 ≤ (J+1)l, also when
J=0. Given any coefficient strictly above (7), first choose l at
p=0 in the coefficient alone, then choose p strictly positive by
continuity. This works since b_l tends to zero and the partial sums
at zero tend to the series in (7). Absorb the fixed remainder and
log₂(2l) by taking k sufficiently large. This choice works simultaneously
for every box size and schedule, so it also bounds the supremum.
[ReadStates](ReadStates.lean) checks the actual preparation and the
uniform conclusion for two histories. [ReadDepth](ReadDepth.lean)
handles the incomplete block.

**Numbers.** In the four-day example the starting term in bits is
64(2/3)+6 = 146/3. Substituting it for 138 in both comparisons above
preserves both strict inequalities. [ReadExample](ReadExample.lean)
derives T < 2^45 and, given the four discounted costs with the stated
sum, T < 2^26. [ReadDigits](ReadDigits.lean) checks all four integer rows in the Lean
kernel and derives each real logarithm bound. [ReadCoins](ReadCoins.lean)
sums over every bit string, including all multiplicities, to obtain the
64th power of the one-wire sum even in rotated axes. [ReadBiased](ReadBiased.lean)
supplies the missing premise of the discounted comparison. The previous
histories still have the full 64-wire allowance.

Run **python3 research/frame/check_read.py** for the combined replay.
[Row 91q in both editions](../../monograph/delivery_ages.tex) gives the
forward proof. [Row 91r](signed_reserve.md) gives the separate entropy and
cancellation argument. RESERVOIR-READ still requires independent comparisons.

## Which histories have to use the coins?

[ReadSixtyFour](ReadSixtyFour.lean) checks this at the device boundary.
It takes two pasts of the same fixed machine. Count back T inputs on both
and start the comparison there. Feed those common inputs forward in
chronological order. Linearity gives exactly the half difference used
in the trace-distance test. The pasts may use different inputs before
the common stretch.

* For arbitrary allowed inputs, **device** bounds the first passing
  length by 2^45 at every working width.
* For the **biased** comparison, only the T common inputs need the
  spectrum of 64 independent nine-in-ten coins. Their axes can change
  on every step. A difference above one quarter implies T < 2^26.
  This is a restriction on that suffix. It would be wrong to put a
  2^26 ceiling on all inputs of a machine merely because it can accept
  those coins.

Both results use retention one half. The separate five-wire example
changes retention and tolerance. It cannot rank five wires against 64.

### Where to check the finite comparisons

| Same 64-wire allowance | Proof | Book | Specification |
| --- | --- | ---: | ---: |
| Entropy gives 2^59 | [SignalExample.depth64](SignalExample.lean) | 665–666 | 150 |
| Four deliveries with their ages give 2^45 | [ReadExample.wires](ReadExample.lean) | 669 | 152 |
| Biased common deliveries give 2^26 | [ReadBiased.bound](ReadBiased.lean) | 669–670 | 152–153 |
| Cancellation on eight places | [SignEight](SignEight.lean) | 672 | 155 |
| Two normalized signs give 2^46 | [SignExample.ceiling](SignExample.lean) | 673–674 | 156 |

The sign argument gives a weaker numerical ceiling than the age
argument here. It checks a different way of accounting for the two
surviving parts of a difference. It cannot justify ignoring their
normalization.
