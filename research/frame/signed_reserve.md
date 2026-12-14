# How much can cancellation hide?

Both editions include [the proof of row 91r](../../monograph/surviving_signs.tex).
It strengthens [RESERVOIR-LIMIT](reservoir_limit.md) under the same two
imported matrix inequalities. The same model and review limits apply.

Give me two piles of votes, one for each answer. Before you give them
to me, cancel every vote you can pair with its opposite. What's left
may look remarkably unanimous. Charging the box only for the average
*before* cancellation could make a wildly optimistic prediction about
what it forgets.

I want to keep two accounts. One asks how much of yesterday's difference
is left. The other asks how concentrated each side of that difference
can get. The trick here is to let the first account cover the increase
in the second when we divide by a smaller surviving mass. The sum of
all those losses is at most one.

## Claim

Use natural logs, normalized trace τ, common fresh preparations and
independent noise of retention 0 < q < 1 as in the [first proof](reservoir_limit.md#the-claim-and-the-units).
A common step replaces kᵢ qubits, operates unitarily, then applies
the noise. Put a=q², cᵢ=kᵢ ln 2, f=1/(2a). Let c bound every cᵢ.
Write dᵢ for the trace distance at step i. Suppose d_T > ε > 0
after T ≥ 1 steps. Let hᵢ be the larger entropy deficit of the
two normalized signs defined below. Pick

    0 < p < 1−a,    B = a/(1−p−a),    A = ε 2^(−1/p),
    H ≥ max{d₀ h₀, (ac+1)/(1−a)},    M = (H/ε + c + f + 1/a)/ε.

Then

    T ln(A T) ≤ B/(1−a) [ Σ cᵢ + T f + M(d₀−d_T) + h₀−h_T ].       (5)

An echo start with the same prior supply cap permits H=(ac+1)/(1−a).
For the memory depth W with k incoming wires per tick this gives

    limsup log₂ W(q,k,ε)/k ≤ q²/(1−q²)².                            (6)

That divides the [earlier ceiling](reservoir_limit.md) on the exponent
by 1+q². The cost f per tick makes (5) worth comparing to the earlier
bound separately for each finite example. The [age calculation](backwards_read.md)
gives a tighter ceiling by tracking the square of the difference.
Here we follow the surviving part of each state separately.

## Read the slope at one

[SignSlope](SignSlope.lean) and [SignContract](SignContract.lean) use
the dial and delivery inequalities already checked in the age proof.
For positive semidefinite Z of normalized trace one, the slope of
|Z|ᵣ at one is I(Z) = τ(Z ln Z). Differentiate ln(τ Zʳ)/r and take
the exponential back. Zero eigenvalues contribute a constant zero
near one. The two comparisons for r just below one are

    |Z|_{1−a(1−r)} ≤ |N_q Z|ᵣ
    exp(−cᵢ(1−r)/r) |Z|ᵣ ≤ |Pᵢ Z|ᵣ.

Both sides equal one at one. Subtract one and divide by r−1, which
reverses the inequalities. Taking the limit gives I(N_q Z) ≤ a I(Z)
and I(Pᵢ Z) ≤ I(Z)+cᵢ. The next section gives an alternative
derivation of the first comparison.

## Why entropy contracts by a

[The block argument](../../monograph/noisy_dial.tex) derives the
entropy inequality directly. Here is a second derivation using
(S3) alone for this part. In dimension N
use τ = Tr/N. For positive Z with τZ=1 put D(Z)=τ Z ln Z, taking
0 ln 0 = 0. This is ln N minus the entropy of the density matrix Z/N.

Let Pᵢ replace wire i by the uniform state. These commuting projections
are self-adjoint for the trace pairing. Write L=Σ(I−Pᵢ). The product
noise of retention exp(−t) is exp(−tL), by expanding one commuting
factor per site. Take F=√Z. The logarithms of both sides of (S3)
agree at t=0. The derivative on the left is −τ F L(F), by
differentiating the squared norm, which starts at one. On the right,
differentiate ln(τ F^u)/u at u=2 and multiply by the derivative −2
of u=1+exp(−2t). Since τ F²=1 the result is −D(Z)/2. Thus

    2 τ F L(F) ≥ D(Z).

Each Pᵢ is the average of conjugation by the four single-wire Pauli
matrices including the identity. This follows by checking their action
on the identity and the three traceless Pauli matrices. For Z positive
definite, diagonalize it with eigenvalues xⱼ. For any such conjugation
by U, the contribution to τ(ln Z)L(Z) before averaging is

    (1/(2N)) Σ |Uⱼₗ|² (xⱼ−xₗ)(ln xⱼ−ln xₗ).

Indeed U is Hermitian, so the weights are symmetric, with every row
and column summing to one. For τ F L(F) the product is instead
(√xⱼ−√xₗ)². The first product is at least four times the second by
Cauchy–Schwarz on the integrals of 1 and 1/x between the two values.
Hence τ(ln Z)L(Z) ≥ 2D(Z). Along Z(t)=exp(−tL)Z the derivative of
D is the negative of that quantity. To see the trace derivative,
differentiate polynomials cyclically under the trace and approximate
the derivative of x ln x uniformly on the positive spectral interval,
integrating to approximate the function as well. The identity part
of the derivative vanishes because the trace is constant. Positive
lower and upper spectral bounds persist by positivity and unitality.
Consequently exp(2t)D(Z(t)) is nonincreasing. Replacing Z by
(1−δ)Z+δI and letting δ decrease to zero includes singular inputs.
At retention q we have proved D(noise Z) ≤ a D(Z).

Replacement first raises D by at most cᵢ. Indeed discarding kᵢ
qubits can lower entropy by at most their log dimension by
subadditivity, and the independent fresh state has nonnegative
entropy. A unitary leaves D unchanged. Iteration from any finite
past with deficit at most ln N gives an echo deficit at most
ac/(1−a) for each history, by the geometric sum and continuity.
Keep N fixed while taking the past farther back.

## Cancelling without losing the account

Take two positive matrices U,V of normalized trace one. Let t be
half the trace norm of U−V under τ. Suppose t>0. Divide each of
the positive and negative parts by t to get Z₊, Z₋ of normalized
trace one. Work in axes that diagonalize U−V. If its diagonal is x, with
u and v the diagonals of U and V in those axes, then xᵢ = uᵢ−vᵢ.
The two lists max(xᵢ,0) and max(−xᵢ,0) each sum to Nt, since the
signed sum is zero and the sum of absolute values is 2Nt. Dividing
each by t gives the two unit-mean states and U−V = t(Z₊−Z₋).

Now max(xᵢ,0) ≤ uᵢ and max(−xᵢ,0) ≤ vᵢ. These are scalar
comparisons on one diagonal. Each uᵢ is an average of eigenvalues
of U with weights given by the squared magnitudes of the changes
of axes. The weights sum to one along each row and each column.
By convexity the mean of uᵢ ln uᵢ is at most D(U). Likewise for V.
This lets us compare the two signs with their respective parents
even when U and V cannot be diagonalized together.

D is nonnegative by convexity of x ln x and the unit mean.
If 0 ≤ y ≤ x, then y ln y ≤ x ln x + 1/2. For y ≥ 1 use
monotonicity, otherwise use y ln y ≤ 0 and the minimum −1/exp(1) of
x ln x. Thus

    t D(Z₊) = τ[(t Z₊)ln(t Z₊)] − t ln t ≤ D(U) + 1/2 − t ln t.

Can we just cross out the last term? Try these two ordinary lists of
probabilities on eight places. Put half of the first list on place one,
half of the second on place two and share the remaining half of each
equally among places three through eight. The common six entries
cancel. Both surviving signs now point to a single place. In the
normalization above each original deficit was

    (ln 4 + ln(2/3))/2.

Indeed the scaled entries are 4, 0 and six copies of 2/3, with the
first two entries exchanged in the second list. Each surviving deficit
is ln 8 and t=1/2. The increase after weighting by t is (ln 3)/2,
strictly above 1/2 because exp(1)<3. This disproves the shortened
inequality already for diagonal matrices. Allowing the normalization
term covers the example. [SignEight](SignEight.lean) constructs the
two lists, checks their means and surviving masses and proves both
strict failures. [SignDiagonal](SignDiagonal.lean) checks the change
of axes, [SignCancel](SignCancel.lean) the weighted inequality and
[SignBoth](SignBoth.lean) the simultaneous construction and estimates.

We need both −t ln t ≤ 1/2 and −t ln t ≤ 1−t. The first follows
from the same minimum, the second from ln(1/t) ≤ 1/t−1. Apply
these inequalities to either sign. In particular applying the first
to the two actual echo states scaled by N gives the promised
d₀ h₀ ≤ ac/(1−a)+1 ≤ (ac+1)/(1−a).

## One tick

Write the difference of the two scaled states as d(U−V), where U,V
are its normalized signs, and h=max{D(U),D(V)}. The two parts have
equal mass d because the difference is traceless. We can apply the
same maps to U,V separately by linearity. In particular a replacement
is the partial trace followed by tensoring with the prepared state.

Let b be the distance after replacement and the unitary, and e the
distance after noise. The surviving fractions for the pair U,V are
b/d before noise and e/d after. Thus d ≥ b ≥ e > ε. Write h' for
the deficit of the more concentrated normalized sign at the end of
the tick. The full separate outputs have deficits at most a(h+cᵢ).
Use the preceding cancellation inequality with t=e/d to get both

    e h' ≤ a(d h + d cᵢ) + d,
    e h' ≤ a d(h+cᵢ) + d/2 + (d−e).

For the first, use −t ln t ≤ 1/2. For the second use −t ln t ≤ 1−t.
The first shows dᵢ hᵢ ≤ H by induction, since a(H+c)+1 ≤ H.
Write

    R = [d(h+cᵢ+f) + (d−e)/a]/e.

The second gives h' ≤ aR. **Before** noise the two separate outputs
have deficits at most h+cᵢ. This time take t=b/d. The larger deficit
of the two normalized signs right before noise is at most

    [d(h+cᵢ) + d/2 + (d−b)]/b ≤ R.

Here f ≥ 1/2 and a ≤ 1. This step uses a new pair of signs before
noise. It would be wrong to assume the original pair stayed disjoint.

Let G denote either of these pre-noise signs. For r=1−a/(1−p) the
weighted arithmetic mean of exp((r−1) ln x) on its positive
eigenvalues x, with weights x/N, is τ G^r. The weights sum to one.
Jensen gives ln(τ G^r) ≥ (r−1)D(G). Hence |G|ᵣ ≥ exp(−B R).
Use the [two-effect test](reservoir_limit.md#how-much-of-the-distinction-is-lost)
on these signs. One of its error effects has normalized trace at
least half and thus p-norm at least 2^(−1/p). The unequal-exponent
reverse inequality bounds that error from below by 2^(−1/p) exp(−BR).
The minimum sum of errors is 1−e/b. Multiplying by b ≥ ε gives

    d−e ≥ A exp(−BR).

## Where the extra cost goes

By the uniform bound, h ≤ H/ε. In particular

    R − (h+cᵢ+f) = (d−e)(h+cᵢ+f+1/a)/e ≤ M(d−e).

Use the [same shared theorem](TwoBudgets.lean) via
[ReservoirLimit.ceiling](ReservoirLimit.lean). Its contraction is
now a and its supply at tick i is cᵢ+f+M(dᵢ−dᵢ₊₁). Indeed the
next deficit is at most a times the sum of the current deficit
and that supply, and replacing R by this larger total only
weakens the required loss bound. The supplies telescope to give
(5). The entire correction for conditioning on survivors is bounded
by M, even for a very long run.

Hold q, ε, p fixed. For an echo with c=k ln 2, M and h₀ are O(k+1)
uniformly in the total width. For T ≥ k divide (5) by T ln 2, use
h_T ≥ 0 and obtain log₂ T ≤ B k/(1−a) + O(1). Shorter times
already have log₂ T ≤ log₂ k. As in the first proof the last
separating length and the depth differ by one. Take the upper
limit after division by k, then send p down to zero. This proves (6).

## The same 64-wire allowance

Take q=1/2, ε=1/4, k=64, p=1/8. Then A=2^(−10), B=2/5,
B/(1−a)=8/15 and f=2. Since 2/3 ≤ ln 2 ≤ 1 (integrate 1/x
on [1,2], using the tangent at 3/2 below), H=23 suffices,
h₀ ≤ 92 and we can use M=648. If any pair still separates at
T=2^46 common steps, (5) implies

    46 ≤ 10+(8/15)(64+3+1110/2^46) < 46.

Thus the proposed ceiling drops from 2^59 to 2^46. The budget
of 64 counts fresh wires at each step, with arbitrary total width.
Both estimates bound what any design can do under these assumptions.

[SignedReserve.lean](SignedReserve.lean) checks the scalar cancellation
estimates on finite lists, the eight-place gap, the allowance for
survivors, the use of the shared ceiling,
the strict coefficient comparison and final rational arithmetic.
The [combined replay](check_read.py) also checks the step with two
cancellations in [SignDay](SignDay.lean), the finite bill (5) in
[SignRun](SignRun.lean), the passage from separate past histories
in [SignHistory](SignHistory.lean) and the uniform cutoff for (6)
in [SignUniform](SignUniform.lean). [SignExample](SignExample.lean)
checks the 64-wire case. Run `python3 research/frame/check_read.py`.
The entropy argument uses the shared channel estimates and does
not assume the depth conclusion of 91q. Optimality, any quantum
advantage and independent comparisons under ADVANCE remain open.
