# What do the old votes cost?

[The extra row](two_ages.md) gives a ballot a second trip through the
counter. Can we exploit that trick forever? Imagine someone saving all
the ballots, or sending twice as many new ones on Monday and none on
Tuesday. How do we put a ceiling on what any such machine can do?

Charge only the deliveries. Keep a second account for how concentrated
the remaining difference between the two histories is. Noise thins that
out. The [same inequality](TwoBudgets.lean) used for the alarm and the
sealed pair turns the two accounts into a bound on the number of ticks.

[The hand proof](../../monograph/reservoir_limit.tex) follows
[the noise inequalities](../../monograph/noisy_dial.tex) in both editions.
The full replay is **python3 research/frame/check_signal.py**.
[SignalStates](SignalStates.lean) proves that running two separate states
and taking their scaled half difference agrees with propagating the
difference directly. It also permits any earlier delivery up to the cap.
[SignalDepth](SignalDepth.lean) sums an arbitrary schedule and proves
the uniform exponent. [SignalExample](SignalExample.lean) specializes
the bound and compares it to the printed formula. The separate search
for stronger prior results remains open under ADVANCE.

[How much can cancellation hide?](signed_reserve.md) uses entropy
of the two surviving signs to reduce the limiting coefficient here
by another factor of 1+q². It costs a constant per tick, so retain
both bounds when checking a finite example.

## The claim and the units

Use the [October 19 model and comparison](two_ages.md#which-question).
Fix 0 < q < 1, 0 < ε < 1. All logs are natural unless marked otherwise.
Allow any number n of qubits. During a common suffix of length T the two
histories receive identical preparations at step i on kᵢ fresh wires,
followed by a common unitary and independent depolarization of retention q
on all wires. These maps can vary with i, with no outside feedback. The
constant-k fixed-unitary machine is a special case.

Set θ = 2q²/(1+q²). Choose any 0 < p < 1−q². Define

    r = 1−q²/(1−p),     B = (1−r)/r = q²/(1−p−q²),
    A = ε 2^(−1/p) (ε/2)^(2B),     C = B/(1−θ).

Write Xᵢ = 2ⁿ(ρᵢ−σᵢ)/2 for the difference, with ρᵢ, σᵢ the states
after i common steps. Use normalized trace τ = Tr/2ⁿ and the norm
|X|ₐ = (τ |X|^a)^(1/a), a quasi-norm when a < 1.
Then dᵢ = |Xᵢ|₁ is ordinary trace distance. Put hᵢ = 2 ln |Xᵢ|₂.
If d_T > ε and T ≥ 1, then

    T ln(A T) ≤ C [ (Σ kᵢ) ln 2 + h₀ − h_T ].                     (1)

The charge includes the initial concentration. An arbitrary pure start
can make that term grow with n. For echo states with at most k fresh
qubits on each step **before** the suffix, it is at most
θ k ln 2/(1−θ), independent of n. Also h_T ≥ 2 ln ε.

For the original fixed-k memory depth this implies

    limsup as k → ∞ of log₂ W(q,k,ε) / k ≤ q²(1+q²)/(1−q²)².         (2)

This coefficient is q/(1+q) times the coefficient β in equation (3)
of Baumann, Stein and Linnhoff-Popien, strictly less than half for
0 < q < 1. A reduction in the exponent of an upper bound gives a
stronger exclusion. It does not say any particular device runs faster.

## Which inequalities are used

See Supplement III.A, equations (S3) and (S4) and the exponent ranges
immediately following them in the [source copy](../papers/source-check.md).
Write N for the product depolarizing channel. We use two facts.

* For Hermitian Y, |NY|₂ ≤ |Y|_(1+q²). This is the instance of King's
  hypercontractivity theorem used for (S3). For Hermitian input of
  either sign, split into positive and negative parts. Their noisy
  images are positive, so their trace product is nonnegative. Adding
  them instead of subtracting can only increase the output 2-norm.
* For positive M,G, τ(M N G) ≥ |M|ₚ |G|ᵣ when 0 < p,r < 1 and
  q² ≤ (1−p)(1−r). We need the unequal exponents in the statement
  following (S4), attributed there to Cubitt, Kastoryano, Montanaro
  and Temme, Corollary 14. The symmetric displayed formula alone is
  insufficient. If strict positivity is needed add a positive scalar
  times the identity to each matrix and pass to the limit.

The October manuscript gives both ranges in Supplement III.A. Its
references 33 and 34 identify [King](https://doi.org/10.1007/s00220-014-1982-4)
and [Cubitt and colleagues](https://doi.org/10.1063/1.4933219).
The comparison here is with the authors’ October 19 PDF, SHA-256
`f450ca6f27b70e5e10a8464532ab43dd6a593ffaf4ab6171365b777befabd3a9`.
Theorem 1(i), equation (3), uses a fixed encoding rule, k reset wires,
a fixed unitary and retention q on every wire. In particular the
exponent multiplies k in base two and the trailing logarithm is natural.
The comparison uses exactly that model as a special case. Downloads of
the two earlier originals returned HTTP 403 on December 14, 2026.
Direct attribution and priority checks remain open under ADVANCE.
Both inequalities are proved here without importing either result.
Neither p=0 nor a reverse inequality for an indefinite difference is used.

## Why the cost stays on the books just once

In step i let Y be Xᵢ after replacement and the unitary, before noise.
Put cᵢ = kᵢ ln 2. Trace distance contracts, hence
1 ≥ dᵢ ≥ |Y|₁ ≥ dᵢ₊₁ > ε. Indeed the trace norm of a Hermitian
difference is at most the sum of the traces of its positive and negative
parts after any positive trace-preserving map.

What does one fresh wire buy? A wire prepared with a fair coin and
one reset to zero take up the same space. Their best possible gains
in squared norm are one and two respectively. Here is the calculation
including a delivery partway between them.

Write P(X) for the sum of squared absolute entries, so the normalized
squared norm divides P by the dimension. Split X into m by m blocks
X_ab, where m = 2^kᵢ. The old wires may be correlated with the rest.
Discarding them leaves Z = ∑ₐ X_aa. For each entry take the square
of the absolute value of this sum and apply Cauchy–Schwarz. Summing
over the entries gives

    P(Z) ≤ m ∑ₐ P(X_aa) ≤ m P(X).

The same independently supplied density matrix D goes to both
histories. The replacement has blocks D_ab Z. Hence its power is
P(D) P(Z), and the unitary preserves that product by cyclicity of
trace. The initial and final dimensions agree. Consequently

    |Y|₂² ≤ m P(D) |Xᵢ|₂².

The factor is sharp. Put the discarded wires in the completely mixed
state and let the retained wires carry any nonzero difference Z.
Then X = (I/m) ⊗ Z has equal diagonal blocks Z/m and zero off-diagonal
blocks. Both inequalities are equalities. A nonzero traceless Z for
two histories needs at least two retained levels. This proves a
single-step optimum. It gives no guarantee that a later noise layer
will preserve the signal.

The eigenvalues of D are nonnegative and sum to one. Their squared
sum P(D) lies between 1/m and one by Cauchy–Schwarz and squaring the
sum. Thus 2 ln |Y|₂ ≤ hᵢ + ln(m P(D)) ≤ hᵢ + cᵢ.
[PortPower](PortPower.lean) checks the upper estimates, including
the logarithmic bound with cᵢ. Run `python3 research/frame/check_reservoir.py`
from the repository root. The equality argument above is on paper.

Interpolate by Hölder on the singular
values with 1/(1+q²) = 1−θ + θ/2. Using (S3),

    |Xᵢ₊₁|₂ ≤ |Y|₁^(1−θ) |Y|₂^θ,      hᵢ₊₁ ≤ θ(hᵢ + cᵢ).       (3)

## Can the box live on what it started with?

Say the postman started coming last Tuesday. We could have filled
the entire box with clean paper on Monday. Why should a rule about
the mail tell us how much we have to write on? We have to carry
Monday's allowance through the calculation and see what becomes of it.

Keep the box fixed. Write d = 2ⁿ for its dimension and w(Z) = d P(Z).
For one density matrix ρ, w(ρ) = |dρ|₂² lies between 1 and d by the
purity bounds above. Count **backwards** from the first common letter.
Call the state just before that letter ρ₀ and the state s ticks earlier
ρₛ. An echo history gives such a state at every earlier time. Let
Hᵢ = ln w(ρᵢ), c = k ln 2 and b = θc/(1−θ).

During the tick from i+1 to i the delivery costs at most c. The scaled
state has normalized 1-norm one. Thus the same smoothing argument as
in (3) gives Hᵢ ≤ θ(Hᵢ₊₁ + c). Now b = θ(b+c). Subtract this equality
and apply the resulting inequality s times to get

    H₀ − b ≤ θ^s (Hₛ − b) ≤ θ^s (ln d − b).

This also gives a finite answer for Tuesday's box. For an entire
past, let s grow at fixed d. Since 0 < θ < 1 the right side tends to
zero. Thus w(ρ₀) ≤ exp(b). We need no convergence of the older states
themselves. If we let the initial log allowance grow like b + θ^(−s),
the last estimate would still allow one extra unit. That is why we
take the limit separately for each box.

The other history σ has the same bound even if its letters were
different all the way back. For each entry use |x−y|² ≤ 2(|x|²+|y|²),
then sum. The half in the definition of X₀ matters here.

    |X₀|₂² = w(ρ₀−σ₀)/4 ≤ (w(ρ₀)+w(σ₀))/2 ≤ exp(b).

When the final distance exceeds ε the initial difference is nonzero.
Taking logs gives h₀ ≤ b. At the other end |X_T|₂ ≥ |X_T|₁ > ε
by Cauchy–Schwarz with normalized trace, so h_T ≥ 2 ln ε.

## How much of the distinction is lost?

The test has to tell the positive part of Y from the negative part.
Call their normalized versions G₊ and G₋. Both parts have trace
|Y|₁/2 under τ, so τG = 1 and

    |G|₂² ≤ 4 |Y|₂² / |Y|₁² ≤ (2/ε)² exp(hᵢ+cᵢ)

for either G. For any test 0 ≤ M ≤ I reporting plus, the sum of
its two conditional error probabilities is

    τ((I−M) N G₊) + τ(M N G₋).

Its minimum is 1−|NY|₁/|Y|₁. To see this, rewrite the sum as
1−2 τ(M NY)/|Y|₁. Diagonalize NY. The best diagonal of M is one
on positive eigenvalues and zero on negative ones. Those positive
eigenvalues have normalized sum |NY|₁/2.

One of the two error effects has trace under τ at least half. Call
it H and take its corresponding G. Since H^p ≥ H, |H|ₚ ≥ 2^(−1/p).
Hölder applied to G^r and G² with weights 1/(2−r) and (1−r)/(2−r)
gives 1 = τG ≤ (τG^r)^(1/(2−r)) (τG²)^((1−r)/(2−r)).
Hence |G|ᵣ ≥ (τG²)^(−B). By the unequal-exponent reverse inequality
the error for this effect alone is at least

    2^(−1/p) (ε/2)^(2B) exp(−B(hᵢ+cᵢ)).

This holds even for the best test. Multiply by |Y|₁ ≥ ε and include
any earlier loss in replacement. We have proved

    dᵢ − dᵢ₊₁ ≥ A exp(−B(hᵢ+cᵢ)).                              (4)

The effect and the state have different jobs. The effect already covers
half the space. We can pay a large fixed factor for that half. Charging
the concentration of the state at the same exponent would make us pay
the larger price on every extra fresh wire.

## Why one list needs rescaling

Try a list of eight numbers. Put a 4 in two places and zeros in
the other six. Its average is one. Its average square is four. Halve
the two 4s. Now the average is a half and the average square is one.
If we applied the last lower bound to this new list, we'd predict
a size of at least one. Take r = 1/2. The actual size is the square of
the average square root, or 1/8. We need that division by |Y|₁/2
when we form each G.

Here are both calculations with the zeros left in. Write M(a) for
the average of the a-th powers of all the entries of a nonnegative
list x. For a,b > 0 and u > 1, split x^(a+b) into the product of
(x^a)^(1−1/u) and (x^(a+bu))^(1/u). Apply Hölder with exponents
u/(u−1) and u to the uniform average. This gives

    M(a+b) ≤ M(a)^(1−1/u) M(a+bu)^(1/u).

* Take the singular values of Y. With a = 1, b = q² and u = 1/q²,
  the first factor is at most one, so M(1+q²) ≤ M(2)^(q²).
  Raise to 1/(1+q²), apply (S3) and take twice the log. This gives
  the coefficient θ in (3). It works even for the halved list.
* Take the eigenvalues of G. With a = r, b = 1−r and
  u = (2−r)/(1−r), the left side is exactly one. Raise both sides
  to (2−r)/r and divide by M(2)^((1−r)/r). This gives the lower
  bound on |G|ᵣ used in (4).

For the original list M(a) = 4^(a−1), so both interpolations are
equalities. That says nothing about equality in the noise estimates.
[PortMoment.lean](PortMoment.lean) checks both deductions and the
half-space test under the stated (S3) and (S4) premises.

## Where the shared theorem enters

Use mᵢ = dᵢ/2 and uᵢ = (hᵢ + Σ_{j=i}^{T−1} cⱼ)/(1−θ).
Equation (3) gives uᵢ−uᵢ₊₁ ≥ hᵢ+cᵢ. The latter can be negative.
The tangent argument needs only the step inequality and the total
mass bound, so it still applies. In detail, (4) gives

    2(mᵢ−mᵢ₊₁) ≥ A exp(−B(uᵢ−uᵢ₊₁)).

Multiply by T and use exp(x) ≥ 1+x with x = ln(AT)−B(uᵢ−uᵢ₊₁).
Sum and use 2(m₀−m_T) ≤ 1. This is precisely
[TwoBudgets.logarithmic](TwoBudgets.lean) with constant A/2.
It gives (1). Each delivery occurs once, however long any ballot
survives. Taking the largest delivery instead of summing the actual
deliveries would lose the bound for uneven schedules.

For example, two wires, none, then one costs three. Replacing the daily
number by the peak charges six. [SignalDepth.uneven](SignalDepth.lean)
uses the negative cumulative delivery count times ln 2 as the remaining
allowance, so successive differences charge exactly the day's wires.
Its successor bound needs only a total of at most kT during that common
stretch. The infinite past separately requires a cap at each tick.
The proof gives no permission to substitute an average there.

## Passing to depth and checking a number

### A cutoff that works before we choose the box

The order of the choices matters. If I let the box get bigger each time
you give me another fresh wire, does the same estimate still work?
Write L = ln 2, b = θL/(1−θ), d = 2 ln(1/ε) and C = C(p) as above.
For a fixed admissible p, the suffix estimate and the echo budget give

    T ln(A T) ≤ C [k T L + b k + d].

Suppose k ≥ 1. The depth W counts the first length at which no pair
still separates. Every positive T below W therefore obeys this inequality.
One can also take W to be any proposed lower bound on the depth. We
needn't find a single pair, or even a single circuit, that works for all T.

If T ≥ k, divide by T. Since k/T ≤ 1 and 1/T ≤ 1, then

    ln(T+1) ≤ C L k + L + C(b+d) − ln A.

Here the extra L pays for counting T+1 instead of T. If 0 ≤ T < k,
use T+1 ≤ 2k and ln(C L k) ≤ C L k − 1. Since L ≤ 1 this gives

    ln(T+1) ≤ C L k − ln(C L).

Take H to be the larger of the two constant terms. At T = W−1 these
bounds give ln W ≤ C L k + H, including W = 1. In particular arbitrary
finite lower bounds on W cannot all hold for the same k.

Now name any target c above C(0). By continuity choose a **positive**
admissible p so small that C(p) < c. Freeze it. Even if A is tiny,
H is now a fixed finite number. Choose an integer K ≥ 1 greater than
H/((c−C(p))L). Every k ≥ K gives log₂ W/k ≤ c, uniformly over all
the boxes. This proves (2) without using the reverse inequality at
exponent zero. [SuffixRate.uniform](SuffixRate.lean) checks this deduction
from the separating-suffix bound. It does not assume an optimal box exists.

For q=1/2, ε=1/4, k=64 and p=1/16, take T=2^59. Then θ=2/5,
B=4/11, C=20/33, and (1) would force

    59 ≤ 2 + 16 + 24/11 + (20/33)(64 + (128/3 + 4)/2^59) < 59.

So W ≤ 2^59. The right hand side of equation (3) in the cited paper
exceeds 2^112 at these same settings. These are ceilings. Neither
claims a machine can actually reach either time.

[ReservoirLimit.lean](ReservoirLimit.lean) checks the reserve calculation,
application of the shared theorem, exponent algebra, continuity and
last arithmetic contradiction. It takes (3) and (4) as inputs. [PortHistory.lean](PortHistory.lean) checks the fixed-box
limit, the passage to two histories and the resulting bound in (1)
with b in place of h₀. Its delivery calculation uses the actual
replacement and unitary. Its noise estimate is a premise there, discharged for actual histories by [SignalEcho](SignalEcho.lean).

## Finite runs with actual noise

[SignalSize](SignalSize.lean) derives (3) for the signed difference after
delivery. For (4), split the difference into its positive and negative
parts. Their masses agree because the trace is zero. [SignalTest](SignalTest.lean)
chooses the sign test after noise. Of the two ways it can be wrong,
[SignalLoss](SignalLoss.lean) uses the one with more test space, at least
half the room. The unequal-power bound on that part pays for a loss of
signal. [SignalStep](SignalStep.lean) checks both estimates together.

[SignalPort](SignalPort.lean) allows a relabeling of the wires, replacement
of a chosen block of k wires by an independent state and a unitary.
The input block may be correlated with the rest. Its charge is k log 2.
[SignalChain](SignalChain.lean) starts from two positive matrices of
normalized trace 1/2 each. For positive T, 0 < q < 1, 0 < p < 1 − q² and
final separation strictly above ε > 0, it bounds T log(charge × T)
by the rate times the sum of the delivery allowance and the drop in
log squared size. The allowances may
vary by tick. Run **python3 research/frame/check_signal.py** to replay.

## How much can the two pasts leave behind?

Number past steps backwards, starting with 0 just before the first
common input. Multiply each trace-one state by the number of rows N.
Its average eigenvalue is now one. Its mean squared size is exactly
N times its purity. [SignalEcho](SignalEcho.lean) checks the conversion.
With log squared size g and delivery cap c, the actual channel gives

    g(i) ≤ θ (g(i+1) + c).

Substituting s times leaves at most θ^s log N from the earlier state
plus the geometric sum bounded by θc/(1−θ). Keep the box
fixed while sending s to infinity. [PortHistory](PortHistory.lean)
then gives the same ceiling for each history. It also bounds the squared
size of half their difference by the average of the two squared sizes.
This step takes the average before taking the logarithm.

At the other end, the square of the average absolute eigenvalue is at
most the average squared eigenvalue by Cauchy–Schwarz. Consequently
[SignalWindow](SignalWindow.lean) proves (1) with the bracket replaced by

    total suffix allowance + θc/(1−θ) − 2 log ε.

This covers any two pasts satisfying the actual channel recurrence in
a fixed finite box. It does not establish existence or uniqueness of a
past for a prescribed infinite input sequence.

The [two-age construction](two_ages.md)
and this ceiling still leave a gap. In particular neither tells us
whether quantum operations outperform all classical ones. The
[later comparison](collective_rate.md) uses a different construction
and a sharper upper estimate to address the leading coefficient.
