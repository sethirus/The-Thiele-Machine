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
* [BlockGain](BlockGain.lean) handles the two uses of concavity, the
  coordinate estimates by Cauchy–Schwarz, trace normalization, the reduction
  for an arbitrary corner and the combination of the induction bounds.
  Take the domain of the unit-corner function to be the pairs of diagonal
  values giving a positive two-by-two table with off-diagonal entries one.
  For a zero singular value use any point of that domain with weight zero.
* [Crossing](Crossing.lean) and [ForwardDial](ForwardDial.lean) prove the
  inequalities on every pair, the weighted sums and the differential
  comparisons on the whole interval. The derivative of the trace moment and
  the entropy inequality are explicit inputs in spectral coordinates.
* [TwoDials](TwoDials.lean) checks the endpoint at retention
  √((1−p)(1−r)) and the last Hölder step with an arbitrary nonnegative
  matrix of overlaps having row and column sums one. It reuses the
  weighted inequality in [MixedPort](MixedPort.lean).

## What still has to be checked

Row 91o stays open. Formalize the trace Hessian on the fixed space of
matrices, including repeated eigenvalues. Prove the convergence of the
integrals of the shifted forms there. Show the sign average
and singular-value reduction on the actual blocks, including the limit
at a zero eigenvalue. Prove the trace weights for the Pauli generator,
the moment derivative, the combination across all wire counts and the
endpoint substitutions for the particular channel, including the
passage to singular inputs and extra noise after the equality case. Match the
primary sources and their hypotheses as a separate evidence check.

[The numerical checks](../../tests/test_reservoir_noise.py) exercise
noncommuting blocks, singular corners, an entangled input, the Hessian,
the moving basis, both exponent directions and the pair of tests. These
can find mistakes in a reduction. Passing them cannot complete row 91o.
