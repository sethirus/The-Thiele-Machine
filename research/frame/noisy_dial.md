# Which direction does the inequality go?

The [proof printed in both editions](../../monograph/noisy_dial.tex) derives
the two noise comparisons used by [the reservoir argument](reservoir_limit.md).
It also supplies the inputs to [the crossing proof](../../monograph/crossing.tex).
No source retrieval or priority claim is implied. Check the literature
independently under ADVANCE. The two inequalities themselves are known.

## What is proved on paper

Normalize each trace by its own dimension, including the two-by-two size table.
Scale time so that each wire retains its input with probability exp(−t).
The entropy estimate applies to arbitrary complex square matrices, by applying
the positive case to both sets of singular vectors. The compression step
itself uses a positive block matrix. Substitution of the positive powers of
the moving test yields both dial directions and the unequal-exponent form.
The forward comparison extends to Hermitian differences by positivity.
There is no reverse comparison claimed for arbitrary signed differences.

## Machine coverage

Run **python3 research/frame/check_noise.py** in the configured checkout.
It compiles in fresh space, checks every printed assumption report and stops
on any mismatch. Each result has the following scope.

* [WireBend](WireBend.lean) proves the normalized one-wire inequality up to
  and including the zero eigenvalue at h=1.
* [InverseGain](InverseGain.lean) takes real quadratic form data, the square
  expansion at the solution and convergence of finite sums. It proves the
  maximum comparison, concavity and monotonicity, including passage to the
  pointwise limit. For the paper use the real part of the trace inner
  product. The sign in **part** is negative because the resolvent is
  subtracted. The positive weights include the two integrals on the unit
  interval and a finite cutoff in the logarithm integral.
* [ShiftedGain](ShiftedGain.lean) supplies that form on complex square
  matrices of every finite size. For a positive semidefinite X, a dial s
  between zero and one inclusive and r strictly positive, the operator
  sending Z to (1−s)XZ + sZX + rZ is symmetric in the real trace pairing.
  Its quadratic form dominates r times the squared norm. Thus it has a
  unique solution Z for each right side T. The negative real trace of T*
  times this solution is increasing in the positive semidefinite order
  and concave in X. The proof constructs the solution before using the
  square expansion. It never inverts an unshifted singular operator.
* [LogGain](LogGain.lean) integrates the logarithm through both endpoints.
  For x positive put r=(1−t)/t. The transformed integrand is
  (x−1)/(1−t+tx), the derivative of log(1−t+tx). Its denominator is
  positive even at zero and one. Multiplication by t² gives
  t−1/(x+r) in the open interval. This lets us compare integrands
  without ever dividing by zero at an endpoint.
* [AxesGain](AxesGain.lean) changes to each matrix's own eigenbasis.
  The real trace pairing is preserved. Each shifted coordinate has
  multiplier (1−s)xᵢ+s xⱼ+r. The sum of the squared entry magnitudes of
  the transformed T is the original squared norm.
* [MatrixLogGain](MatrixLogGain.lean) compares the integrands in the
  original coordinates. The constant t times the squared norm is the
  same for every matrix in the comparison. Subtract the shifted inverse
  form, divide by t² on the interior and integrate. The logarithm form
  is increasing and concave on positive definite matrices.
* [HessianGain](HessianGain.lean) integrates over s, giving a separate
  comparison for the curvature sum. The comparison
  holds for the entire sum, including tied eigenvalues. It does not yet
  identify the expression as the derivative of the trace function.
* [TransportGain](TransportGain.lean) proves that a rectangular map
  carrying one matrix action to another still works after applying
  the same scalar function to their spectra. This includes repeated
  eigenvalues. For a unitary change of axes it preserves the trace.
* [PinchGain](PinchGain.lean) flips one matching pair of signs in the
  two halves. Diagonal corners stay fixed. Averaging with the original
  cancels exactly the unwanted entries in that row and column.
  [PinchOrder](PinchOrder.lean) repeats this for an arbitrary finite
  set of coordinates. The gain cannot decrease at any stage.
* [SliceGain](SliceGain.lean) inserts the two coordinates for each
  matching pair and proves that the resulting small table is positive
  definite and acts exactly like the big one on those coordinates.
  Apply the rectangular result and sum the diagonal entries. Each
  coordinate is counted once. Subtracting the trace with the corners
  zero gives the exact sum of the two-by-two gains.
* [ScaleGain](ScaleGain.lean) proves the scaling identity in both
  eigenbases at once. An entry connecting two basis vectors vanishes
  unless their eigenvalues differ by the scale factor. On every surviving
  entry the ordinary product rule for the logarithm gives
  $g(cx)=c^2g(x)+g(c)x^2$. On a two-by-two square, inserting unit
  off-diagonal entries increases the trace of the square by two.
  So normalizing a positive corner of size $c$ gives the extra $2g(c)$
  in the printed formula. Dividing by $c$ preserves positive definiteness.
* [BlockGain](BlockGain.lean) handles the two uses of concavity, the
  coordinate estimates by Cauchy–Schwarz, trace normalization, the reduction
  for an arbitrary corner and the combination of the induction bounds.
  Take the domain of the unit-corner function to be the pairs of diagonal
  values giving a positive two-by-two table with off-diagonal entries one.
  For a zero singular value use any point of that domain with weight zero.
* [Crossing](Crossing.lean) and [ForwardDial](ForwardDial.lean) prove the
  inequalities on every pair, the weighted sums and the differential
  comparisons on the whole interval. The derivative of the trace moment and
  the entropy inequality are explicit inputs at that stage. [WirePath](WirePath.lean) supplies
  them from the matrix equation below.
* [TwoDials](TwoDials.lean) checks the endpoint at retention
  √((1−p)(1−r)) and the last Hölder step with an arbitrary nonnegative
  matrix of overlaps having row and column sums one. It reuses the
  weighted inequality in [MixedPort](MixedPort.lean).

## Two snapshots suffice

Both editions now compare the gain directly on strictly positive
matrices. It uses only the starting and finishing pictures. In particular,
an eigenvalue can meet another one without our having to decide which
is which on the way out.

Write $g(z)=2z^2\ln z$ and $G(X)=\operatorname{Tr}g(X)$.
Let $X,Y$ be positive definite and $T=Y-X$. We first prove that

$$
G(Y)-G(X)-\operatorname{Tr}(g'(X)T)
$$

is increasing and concave in $X$ for fixed $T$. The domain includes
only starts for which both pictures are positive definite.

1. For $x,y>0$ put $z=(1-s)x+sy$. Differentiate
   $g(z)+(1-s)(y-x)g'(z)$. The two first-derivative terms cancel.
   Integrating the rest from zero to one gives
   $g(y)-g(x)-g'(x)(y-x)=(y-x)^2\int_0^1(1-s)(6+4\ln z)\,ds$.
   There is no division by $y-x$. [Scalar check](TaylorGain.lean)
2. Use orthonormal eigenvectors $u_i$ for $X$ and $v_j$ for $Y$,
   with eigenvalues $x_i,y_j$. Multiply each scalar identity by
   $|u_i^*v_j|^2$ and add. Every row and column of weights sums to one.
   The linear term sums to the indicated trace since
   $\sum_j |u_i^*v_j|^2y_j=u_i^*Y u_i$. On the other side,
   $(y_j-x_i)u_i^*v_j=u_i^*T v_j$. [Trace check](CrossGain.lean)
3. To compare different starts we need the same coordinates. Put
   $Z=\operatorname{diag}(X,Y)$ and let $R$ have $T$ in its upper
   right corner and zeros elsewhere. On matrices of this doubled size
   set $Q_Z(A)=(1-s)ZA+sAZ$. In the upper right corner the matrices
   $u_i v_j^*$ form an orthonormal eigenbasis with multipliers
   $(1-s)x_i+s y_j$. All other corners of $R$ vanish. The sum is thus

   $$
   \int_0^1 (1-s)\left(6\langle R,R\rangle+
   4\langle R,(\ln Q_Z)R\rangle\right)\,ds .
   $$

   The inner product is the real part of the trace of the first
   matrix's adjoint times the second. The [corner](CornerGain.lean)
   and [integral](BridgeGain.lean) checks evaluate the shifted inverse
   in these two bases, so no convention for repeated eigenvectors
   affects the equality.
4. Increasing $X$ increases both blocks of $Z$ by the same amount.
   Averaging starts averages the two blocks. Hence $Q_Z$ respects
   order and averages. For $r>0$, the inverse form at $Q_Z+rI$ is
   the maximum over $A$ of
   $2\langle R,A\rangle-\langle A,(Q_Z+rI)A\rangle$, by completing
   the square. Each candidate is decreasing and affine in $Z$.
   The maximum is decreasing and convex. Subtract it from
   $\langle R,R\rangle/(1+r)$ and integrate from zero to infinity.
   Evaluating on each positive eigenvalue gives exactly the logarithm
   form above. The weight $1-s$ is nonnegative. This proves both
   comparisons. [Fixed difference check](TraceGain.lean)
5. Finally let $X$ be block diagonal and $T$ off diagonal. Change
   the signs of the second half of the coordinates. This fixes $X$
   and hence $g'(X)$, since the sign change preserves each eigenspace.
   It sends $T$ to $-T$. The trace of their product is therefore its
   own negative, so it vanishes. The quantity compared is precisely
   the gain $J(X,T)$ in the book. [Block check](SignGain.lean)

* [TileGain](TileGain.lean) proves that the actual gain on a square with
  corners equal to one is increasing and concave in its two diagonal
  entries. [WeightedGain](WeightedGain.lean) uses this to add the
  rescaled gains. A zero corner contributes zero and needs no division.
* [MeanGain](MeanGain.lean) bounds the diagonal squares by the sum over
  all entries. It builds the comparison square by weighting each little
  square by its corner, then filling the two diagonal shortages.
  [JoinedGain.bound](JoinedGain.lean) checks the resulting trace inequality
  directly on positive definite block matrices with a nonnegative diagonal
  corner, including an entirely zero corner. The two diagonal block sizes
  must be positive and the common divisor must be positive.

## Two comparisons on actual matrices

* [CornerAxes](CornerAxes.lean) derives the two sets of axes for any
  square corner. Two maps with equal Gram matrices have the same null
  vectors and preserve the same lengths. Match them on their ranges,
  then extend the isometry. No inverse of a singular corner is taken.
  [FreeCorner](FreeCorner.lean) rotates the entire table with those
  axes, preserving the trace gain and all three squared sizes.
* [ContinuousGain](ContinuousGain.lean) evaluates the trace of
  $Z\ln Z$ by applying the continuous function $x\ln x$ to $Z=X^*X$,
  including zero. [ClosedGain](ClosedGain.lean) shifts both diagonal
  blocks by the same amount. The small comparison square also moves.
  Both sides of the inequality converge as the shift decreases to zero.
* [TraceTotal](TraceTotal.lean) adds the traces of the two diagonal
  blocks. [BlockEntropy.inequality](BlockEntropy.lean) proves the
  complete entropy comparison for a positive semidefinite table,
  with the corner unrestricted apart from positivity of the whole.
  Use the block dimension for the positive divisor $d$.
* [BlockEnergy.inequality](BlockEnergy.lean) proves the energy comparison
  for any old generator that preserves adjoints. Its lift applies the
  old generator to each block and subtracts the equal-block projection
  from the new input as the new wire's contribution.
  [BlockStep.step](BlockStep.lean) joins the two. It requires the bound
  on **arbitrary** smaller matrices and on a single wire. Positivity
  of the large table alone would not justify applying a positive-only
  induction hypothesis to its corner.

## Every positive number of wires

[AllWires.entropy](AllWires.lean) gives $H(X) \le 2E(X)$ for every complex
matrix on $k+1$ wires, of dimension $2^{k+1}$. Each new wire doubles the
list of positions. Its contribution subtracts the average of the two
diagonal blocks from each diagonal block and keeps the off-diagonal
blocks. The old wires act on all four blocks.

* [WireScalar](WireScalar.lean) puts the scale back into the two-number
  inequality, including the case where both numbers vanish.
  [WireBase](WireBase.lean) uses the trace to reduce the positive
  one-wire matrix to those two numbers.
* The corner of a positive matrix can fail to be positive. To use
  induction on that corner we need the result for **arbitrary** matrices
  at the previous size. [TwoCopies](TwoCopies.lean) puts the same singular
  values in each of the two sets of axes. Both positive copies have the
  original entropy. Their average energy is at most the original energy,
  by the nonnegativity of a squared difference.
* [PauliBuilt](PauliBuilt.lean) checks that the one-wire generator is the
  required average of conjugation differences and that adding a wire
  preserves the form needed for the two-copy argument. This lets the
  induction alternate the block step and the passage to arbitrary inputs.

## Following a changing matrix

[WirePath.wires](WirePath.lean) compares the log readings at times zero
and $b$ in **both** directions. Start the dial at $u$ and let it read
$1+(u-1)e^{2t}$ at time $t$. Below one, the log reading increases or
stays put, even on crossing zero. Above one, it decreases or stays put.
The path must be continuous at every point of the closed interval,
positive definite locally there and satisfy $X'=-L(X)$ in the interior.
Here $L$ is the actual sum of wire generators from [AllWires](AllWires.lean).

Three things could go wrong in substituting a matrix for the numbers
on the dial. Here is how the replay checks each one.

1. **Using different weights for the two checks.** For a reflection $W$,
   multiply out the trace pairing of $AW-WA$ with $BW-WB$. Moving the
   last factor round to the front gives twice the pairing of $A$ with
   $B-WBW$. With $A,B$ diagonal, entry $ij$ of the first difference
   is $(a_i-a_j)W_{ij}$. Thus the weights are squared entry sizes,
   divided by two from the pairing, four from the average and the
   dimension from the trace. The identity term vanishes.
   [TraceWeights](TraceWeights.lean) and [WireWeights](WireWeights.lean)
   do this on every wire. [DialWeights](DialWeights.lean) fixes a single
   set of weights **before** choosing the readings and power.
2. **Differentiating a choice of axes.** [TraceSecant](TraceSecant.lean)
   gives another proof of the trace derivative in the printed argument.
   Fix the axes at the first snapshot $X$. In row $i$, subtracting $X$
   on the left means subtracting the scalar $a=x_i$. Put
   $d_a(z)=(f(z)-f(a))/(z-a)$, filling in $f'(a)$ at equality.
   The same row of $f(Y)-f(X)$ is exactly the row of $(Y-X)d_a(Y)$,
   by diagonalizing $Y$ in the scalar identity. Divide by the elapsed
   time. As $Y$ tends to $X$, the second factor tends to $d_a(X)$ by
   continuity of the matrix function on positive inputs. Its column
   $i$ has only the diagonal entry $f'(a)$ available. Sum the diagonal
   to obtain the trace of $X'f'(X)$, including at tied eigenvalues.
   [TracePath](TracePath.lean) checks that limit. [PowerShift](PowerShift.lean)
   subtracts the two powers on the *same* new snapshot. The difference
   vanishes at the old time, so the remaining factor only needs continuity.
   [DialPath](DialPath.lean) adds the two derivatives.
3. **A jump when entries trade places.** [SortedTrace](SortedTrace.lean)
   puts a ruler on each eigenvalue. To keep the chosen entry above a
   threshold $b$ below its initial value $a$, read zero up to $b$, rise
   linearly to $a-b$ at $a$, then stop. If the entry falls to $b$, all
   entries ranked below it read zero. Every higher entry was already
   at the maximum. Thus the sum drops by at least $a-b$, impossible
   near the starting time because the sum is the trace of a continuous
   matrix function. Negating the entries gives the other direction.

## Putting the wires on the clock

Take one wire and let P average the four Pauli conjugations there.
A second wash changes nothing. So D = I − P also satisfies D² = D.
[WashSite](WashSite.lean) writes the partially washed matrix as
X + (q − 1)DX. Washing twice multiplies the retentions. On separate
wires the washes commute, since the earlier wash acts on each of the
four blocks of the new wire in exactly the same way. [BlockSite](BlockSite.lean)
and [WashProduct](WashProduct.lean) prove this and carry positivity and
self-adjointness up to the [full product](WireNoise.lean).

Set q = exp(−t). Differentiating one factor gives −qD, which is also
−D times that factor. Move each D past the other factors. The product
rule now gives precisely the sum in the [wire equation](WashClock.lean).
Before time zero we hold the matrix still. The path is continuous at
zero and the derivative is needed only inside the interval.
[WireBounds](WireBounds.lean) stops at −log q. The forward powers run
from 1 + q² to 2. The reverse powers run from u to 1 − (1 − u)/q²,
including a crossing of zero.

For two tests with 0 < p,r < 1 and 0 < q² ≤ (1 − p)(1 − r), choose
u = 1 − q²/(1 − r). Then p ≤ u < 1 and the reverse endpoint is
−r/(1 − r). Raising p to u can only increase the starting mean by
[Jensen’s inequality](PowerOrder.lean). This gives the slack case
directly. [TestPair](TestPair.lean) pairs the resulting bound with the
other test using [squared overlaps](TestAxes.lean) of their two bases.
Each row and column sums to one even when the tests do not commute.

Add a small positive multiple of the identity to both tests and let it
shrink to zero. [ClosedWash](ClosedWash.lean) takes this limit **after**
pairing, when [the remaining powers](WireGauge.lean) are positive.
[SignedWash](SignedWash.lean) also extends the forward comparison to a
Hermitian difference. Washing its positive and negative parts gives
two positive matrices. The trace of their product is nonnegative, so
subtracting them has no larger squared size than adding them.

[The numerical checks](../../tests/test_reservoir_noise.py) exercise
noncommuting blocks, singular corners, an entangled input, the Hessian,
the moving basis, both exponent directions and the pair of tests.
The proof for every positive wire count is the Lean replay above.
