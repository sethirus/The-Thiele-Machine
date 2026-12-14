# Put the question through the box backwards

A second draft for RESERVOIR-LIMIT. Start with the
[same model](reservoir_limit.md#the-claim-and-the-units). Here is the
difference from the [entropy calculation](signed_reserve.md). A new
delivery gets one coefficient if the reader is just about to look,
a smaller one if the reader has to wait. We can put numbers on those
coefficients by asking what today's decision would have looked like
yesterday.

The proposed base-two ceiling on the exponent of depth per fresh wire is

    limsup log₂ W(q,k,ε)/k ≤ Σ_{j≥1} a^j/(1−a^j),     a = q².           (7)

It is strictly smaller than a/(1−a)² for every 0 < q < 1. Replace
each denominator by 1−a to see this, with strict inequality from
the second term on. At fixed retention and tolerance this still
leaves a gap above [the construction](two_ages.md). The proof uses
the forward smoothing inequality (S3) of the October paper. It
derives the reverse estimate it needs. Priority and verification
are open.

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

For q=1/2, k=64, ε=1/4, take p=1/6 and l=4. Then
b₁ through b₄ are 3/7, 3/37, 3/157 and 3/637. Even the coarse
h ≤ 92 from the preceding proof suffices. A suffix of length
2^45 above tolerance would give J=2^43 and

    43 ≤ 8 + 64(3/7 + 3/37 + 3/157 + 3/637) + 138(3/637) < 43.

The proposed ceiling is now 2^45. The derivation of (8) and (9)
still needs formal replay and a comparison with the primary
literature on reverse hypercontractivity. The estimate concerns the
same fresh-wire model throughout. It says nothing by itself about
the best possible circuit or about physical heat.

[BackwardsRead.lean](BackwardsRead.lean) checks adding layer costs,
the weight formula and its geometric bound, the passage from block
losses to the shared theorem and the rational comparison. The
[four-step tests](../../tests/test_reservoir_limit.py) apply an actual
sequence of three-wire channels to a state and pull a final test
back through the same sequence. They check the intermediate bounds
and agreement of the probabilities on those instances.
