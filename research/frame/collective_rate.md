# What changes with the December construction?

The [new calculation](../../monograph/collective_rate.tex) has a [formal proof](CollectiveTrial.lean) for both 91s and 91t.
The [earlier ceiling](backwards_read.md) and a December construction by
Baumann, Stein and Linnhoff-Popien give the same leading coefficient.
The two-age vote remains a different, weaker construction. All rates here
are logarithms of depth to base two divided by the number of fresh wires.

## Source and comparison

Checked on December 16, 2026. [Version 2](https://github.com/eybmits/fresh-qubits-memory/blob/13d9a4507259b29a0e23c5a598910e5831e6f4f0/paper/memory_limits_prl_2026-12-12-v2.pdf)
of *Fresh Qubits, Not Size, Set the Memory of Noisy Quantum Systems* has
December 11 on page 1, December 12 in its filename and a December 14
repository revision. The [authors' README](https://github.com/eybmits/fresh-qubits-memory/blob/13d9a4507259b29a0e23c5a598910e5831e6f4f0/README.md)
describes a working draft in preparation. Keep the October source for
the earlier comparisons. Do not attribute the collective construction
to the October version. The SHA-256 of the December PDF is
`60f15777ff284948355330def21bb0bf511059a581dfcaec75c107505cf116d4`.

| Condition | December draft | Use in this book |
|---|---|---|
| Daily supply | Fig. 1 and p. 2 replace a fixed port with k input qubits and apply a fixed unitary. | Use precisely this subclass of 91q. Earlier days obey the same bound. There is no average budget or feedback. |
| Noise and reading | Every qubit is depolarized independently with retention q. Depth uses half the trace norm for echo histories agreeing on the last L inputs. | The vote is one diagonal test. The upper estimate allows every test. One crossing opportunity occurs on writing, before L blank inputs. |
| Optimization | Page 2 varies total size, unitary and encoding at fixed k. | The 91q estimate is uniform over those choices. Positive integer depths are witnessed at depth minus one. At large k the bounded set of achievable depths therefore has a maximum. |
| Bounds | Theorem 1(i) and (iii), equations (3) and (5), give upper coefficient a/(1−a)² and lower coefficient Λ(a), for a=q². The discussion on pp. 4–5 asks about the optimum at weak noise. | The delivery-age upper coefficient is Λ(a). It is strictly smaller than a/(1−a)² for every fixed 0 < a < 1. Apply both estimates with exactly the same q and tolerance. |
| Finite size | Supplement VI.A–D, pp. S11–S14, ranks the two majorities separately, stores a flip and the remainder, controls crossings in a stationary comparison chain, then takes the register size large at fixed k. | 91t uses the authors' permutation. A binomial layer bounds its rank gain. A finite exponential-moment estimate replaces the stationary and Gaussian limits. Use the smallest odd N at least k², plus k port wires. |

The floor is attained in the exponent by operations on ordinary bit
strings. Thus entangled codes cannot raise this particular limiting
coefficient if 91q holds. The argument leaves finite-size improvements,
the least width needed, simultaneous limits as q approaches one, storage
of unknown quantum states and the cost of implementing that permutation
as gates outside its conclusion. The loss of the remainder to the next
delivery is essential. The machine has no clean return constraint on
those outgoing wires.

## Which shared theorem is doing the work?

[TwoBudgets.logarithmic](TwoBudgets.lean) bounds the number of steps if
the remaining margin m falls by at least A exp(−B times the amount
spent) at every step and the total fall is at most one half. For J
positive steps it gives J ln(2AJ) ≤ B times the total spend.
[Alarm.clock](Alarm.lean) uses the negatives of cumulative false alarms
and cumulative card costs. [Joined.ceiling](Joined.lean) uses the
remaining negative mass of a partial transpose and negative entropy.
The signs keep a decrease pointing in the same direction in both cases.

For this third application a step is a block of common letters. Let dᵢ
be the remaining trace distance, vᵢ the sum of the discounted delivery
charges including the block's starting cost and C = ε 2^(−1/p).
[ReadWindow.segment](ReadWindow.lean) derives
dᵢ − dᵢ₊₁ ≥ C exp(−vᵢ) from the actual channel and surviving signal.
Set mᵢ = dᵢ/2, uᵢ = −Σ_{j<i} vⱼ, A = C/2 and B = 1.
The margin falls by at most one half over the run because distances
lie in [0,1]. Now uᵢ − uᵢ₊₁ = vᵢ. The shared theorem gives

    J ln(CJ) ≤ Σ vᵢ.

[BackwardsRead.blocks](BackwardsRead.lean) implements that substitution.
[BlockRate.counted](BlockRate.lean) takes care of the incomplete final
block and the conversion to bits. [ReadDepth.trialBound](ReadDepth.lean)
supplies the actual price list. Its geometric ages give Λ in the limit.
Without the age estimate the same argument only bounds depth by a
larger coefficient. Without the joint loss inequality one has no
bound on the number of times the block can be repeated at that price.
The formal check traverses the kernel dependencies of the rate proof
and requires the shared theorem and these intervening steps.

## How to try to break the comparison

1. Check that a history pair at the last failing length uses the same
   preparation for each of its common inputs. Inspect the trace
   normalization in [SignalEcho](SignalEcho.lean) and the uniform bound
   on actual states in [ReadStates](ReadStates.lean). An unrestricted
   initial pure state would change that bound.
2. In [CollectiveRate](CollectiveRate.lean), `meet` takes the lower estimate
   and convergence of its coefficient as premises. [CollectiveDepth](CollectiveDepth.lean)
   connects it to the upper bound using a witness for each positive depth.
   The two checks below narrow the premises. Equation (5) itself remains
   an external lower bound.
3. For the separate finite calculation, try the end of a tied group in
   the rank table. Only the strictly stronger layer is guaranteed to
   precede the chosen string. Above the margin cutoff the test must use
   the capped tilt. Otherwise the third-order error need not be small.
   Check all m washes before increasing m. For the finite proof below,
   read the hypotheses of `CollectiveHistory.exactRate` first.

## Fixed port and order of limits in 91s

On pp. S11–S12 the control, data and flip bits leave exactly k−3 fresh
compression bits. The old rank is recovered from the quotient and the
remainder. The flip flag then recovers the original majority. Extend
this injection once on the unused basis states, so both letters and the
blank use the same permutation. Each input replaces that same port,
including the flag and remainder. Noise follows on every wire.

[CollectiveDepth.fixedPort](CollectiveDepth.lean) checks the inclusion
in 91q. One coordinate bijection and one unitary are shared by both
infinite pasts and the common suffix. The fresh state can vary, including
mixed preparations. The proof starts with trace-one histories obeying
the physical update. It derives the normalized history equations and
the delivery inequalities for each common input. It still requires a
distinguishable pair at the tested length. The theorem does not supply
a pair or assert that every history attains the optimum.

For the lower bound, Corollary S11 counts L+1 chances of a crossing,
starting on the write. Fix q and k first. Lemma S13 retains a factor
strictly below one in (S31), so a finite comparison length M suffices.
Only then does VI.D send the odd width to infinity for those M+1
steps. The limiting signed polarization has a continuous final noise
term for 0 < q < 1. Thus testing a crossing at zero introduces no atom.
This yields a sufficiently large finite width for each k. It gives no
uniform bound on that width as k grows.

[CollectiveDepth.ofEstimate](CollectiveDepth.lean) takes equation (5),
an eventual bound |κₖ − k ln 2| ≤ C ln k and witnesses at positive
optimal depth minus one. It derives convergence of κₖ/k by squeezing
between ln 2 ± C ln k/k, then uses the upper and lower rate proofs.
Closing the external construction and independently checking the
comparison remain separate from these implications.

### Tests on both sides of the optimum

[CollectiveOptimum](CollectiveOptimum.lean) takes the alphabet to be
the set of allowed preparations. Equal letters give equal preparations.
Conversely one may choose one representative for each preparation in
the image of an encoding. Two echo histories with matching preparations
can therefore be expressed using the same letters on the common suffix.

The coordinates matter. Box zero contains one wire, so k port wires
and m working wires use box k+m−1, with k+m positive. The layout splits
the actual bit string after its first k bits. It cannot rearrange the
input and working coordinates by a different permutation each day.
Each past has trace-one states and exactly the specified update going
back arbitrarily far. The source's echo existence and uniqueness are
separate from these conditions. The upper bound applies even to this
whole class of consistent pasts.

* `suffix` reads the last T letters in forward execution order, starting
  at the state T ticks ago. `actualPair` puts both resulting histories
  into the signed trace bound. This includes the empty suffix.
* `allowance` raises the upper limit on deliveries without changing the
  channel. For fixed q and ε, take any c above the sum and an allowance
  w at least k, at least the threshold in 91q and positive. A separation
  after T common letters implies T+1 ≤ exp(c w ln 2). Thus `finite`
  and `least` give a first passing length even for small k.
* `bounded` puts all depths in a finite interval of integers at once.
  For any nonempty family of machines a maximum is attained. At a
  positive optimum d, `attained` gives a machine of depth d and an
  actual failing pair at d−1. `atOptimum` gives the complementary result
  for every permitted machine and pair at d. A shorter common suffix
  imposes fewer equalities, so the failure at d−1 rules out every smaller
  candidate. At zero depth only the passing statement is required.
* `sandwich` uses (5) for any eligible machine at each sufficiently
  large k, even when its depth is strictly below the maximum.
  `both` gives another route. A supplier of trials at the least odd
  width ≥ k² suffices for both families. The proof takes its readout
  at each family's own optimum, so the two depths need never coincide.
  The actual supply of these trials remains a premise.

### Audit of the December lower estimate

The following is a mathematical check of the cited proof on S12–S14.
The comparison that uses equation (5) takes the lower estimate as input.
The separate finite construction below proves both rates without that input.

**Folded noise (S9).** Put N=2H+1, p=(1−q)/2. At distance a from
one pole the number disagreeing with it after noise is the sum of
independent binomials of sizes a and N−a with parameters 1−p and p.
Changing a to a+1 increases the chance of crossing by coupling the
changed bit. Delete that bit and call the remaining count J. At cut
1 ≤ m ≤ H the change in the probability of ending at distance below
m from the nearer pole is q (Pr[J=N−m]−Pr[J=m−1]).

Here is a direct sign check. Pair each of the a high-probability
bits with a low-probability bit. The unpaired count is binomial with
parameter p and even size. Its mass at i below the centre dominates
the reflected mass by the binomial formula. Adding a pair convolves
with (p(1−p), p²+(1−p)², p(1−p)). In coordinates centred at zero,
the differences between left and right masses undergo that same
convolution. At distance one the only boundary contribution is the
zero difference at the centre. Hence the differences stay nonnegative
at every positive distance. The two indices in the cut comparison
are reflections about (N−1)/2. This proves the sign. The new exact
tests check every cut through N=15 and the end of every tied rank group.

**Uniform comparison (S10–S11).** Use the last rank at each distance
to get the largest compressed distance. It increases weakly with the
old distance. Shared uniforms for successive quantiles preserve the
order just proved. Starting the bounding chain at H thus bounds every
initial distance and every letter. Its transition matrix is strictly
positive because every flip mask has positive probability. Its unique
stationary law is the limit of the iteration. Alternatively restart
the comparison just M steps before the wash in question. The bound
from H applies at that wash for every past, so stationarity is not
needed to make the estimate uniform. Starting with a diagonal state
in the remote past and using echo convergence retains the diagonal
law. Sum the L+1 crossing probabilities on each of the two histories.
The difference in majority probabilities is at least 1−2(L+1)p_N
when p_N bounds each crossing. Strict separation for L+1 below
(1−ε)/(2p_N) gives the ceiling minus one in S28, including exact ties.

**Large registers (S12–S13).** Write Q for the standard Gaussian
upper tail. The fair binomial distribution gives the fraction of
strings up to a rank layer. Its largest atom tends to zero. Thus along
any sequence of convergent finite polarizations y the two ends of the
compressed layer converge to the same quantile T(y), where
Q(T(y)) = Q(y)/2^(k−3). Conditional on the prepared string, the
centred noisy signs are independent, bounded and have variance
1−q² each. The triangular-array central limit theorem applies because
each summand divided by the total standard deviation tends uniformly
to zero. The next signed polarization tends to q T(y) + √(1−q²) G,
with G standard normal. For a fixed number of washes, coupling by
independent uniforms and iterating the quantiles gives convergence
step by step. The last signed variable has no atom at zero.

For u>0 the derivative of −ln Q(√u) is the Gaussian hazard at √u
divided by 2√u. Integration by parts gives Q(x) ≥ φ(x)x/(1+x²)
for x>0, with φ the Gaussian density. Differentiating the hazard
divided by x now gives a nonpositive derivative. Concavity and
continuity at zero imply T(y)² ≥ y² + T(0)². Since
Q(T(0))=2^(−(k−2)), the same lower bound and Q(x) ≤ φ(x)/x
give κₖ=T(0)²/2 = k ln 2 + O(ln k).

Complete the square in the conditional Gaussian moment. With
s=1−q², the coefficient A changes to A q²/(1+2As) and the
prefactor is (1+2As)^(−1/2). Starting at A₀=q²/(2s), induction
gives 2Aⱼ=q^(2j+2)/(1−q^(2j+2)). The Gaussian crossing tail
contributes at most one half times the first exponential.
Each compression contributes exp(−2κₖ Aⱼ). Keep the first
prefactor, strictly below one. At fixed k this absorbs the missing
tail of the convergent sum for sufficiently large finite M. The
strict margin survives passage back to sufficiently large finite
odd N. This explains why (5) needs no exchange of infinite limits
and why the argument alone cannot certify N near k².

## From an ordered list to a lifetime

Consider a string which has just lost its majority. Reversing all
votes restores the winning side to the front of the list without
changing its rank in the corresponding list. This is why the same
preparation can act on the relative votes after either letter. Two
reversals put the answer back. Counting every reversal as a possible
error gives an upper bound, even when successive days are dependent.

* [The port](CollectivePort.lean) works in pole and rank coordinates.
  The quotient, remainder and flip flag recover the input on the fresh
  port slice. A single permutation extends this map to all port values.
  Its second command bit is retained even for a blank.
* [The binomial layer](CollectiveLayer.lean) and [rank comparison](CollectiveRank.lean)
  use the entire old tie group for the upper count and a strictly
  stronger group for the lower count. [The square gain](CollectiveGain.lean)
  follows with an explicit allowance. For k² ≤ N ≤ k²+1, B+2 < √k
  and z ≤ B√k, set t = z+2/√N. Then t²/2 ≤ z²/2+4 and
  t⁴/N ≤ (B+2)⁴. Using N+1 ≤ 3k² gives

      z² − y² ≥ 2[(k−3) ln 2 − ln 3 − 2 ln k − 4 − (B+2)⁴].

  This bound can be negative at small k. Dividing by k gives a limit
  of 2 ln 2 for every fixed positive B.
* [One sign](CollectiveSign.lean) has tilted mean v in [−1,1],
  with derivative 1−v². The derivative of 1−v² is −2v(1−v²) ≤ 8.
  Integrating these inequalities from zero bounds the logarithm of
  the moment. [The whole wash](CollectiveWash.lean) multiplies the
  independent one-wire factors over every possible output string.
  [The capped estimate](CollectiveTilt.lean) pays a cubic remainder
  at most 4(qB√k/(1−q²))³/(3√N).
* [The last m days](CollectiveWindow.lean) average over the previous
  day's strings at each step. [The readout](CollectiveReadout.lean)
  uses odd reversal parity on a path of length d+1. If the two final
  probabilities of reading one differ by at most ε, then 1−ε is at
  most 2(d+1) times the per-day crossing bound.
* [The error terms](CollectiveScale.lean) vanish in the exponent
  divided by k. [The finite comparison](CollectiveFinite.lean)
  takes m large enough for a proposed strictly smaller rate, then
  fixes B, then sends k to infinity. [The resulting theorem](CollectiveHistory.lean)
  derives the gain from ranks and uses the same upper proof as 91s.
  Lean checks that both chains of results actually occur in its proof.

### From ranks to actual wires

[CollectiveLists](CollectiveLists.lean) represents a word by its set
of false bits. On an odd number of wires, majority and minority
positions determine the word in both directions. Each group of size
h has exactly N choose h choices of positions. An arbitrary bijection
orders the choices inside that group. Adding the sizes of all earlier
groups gives disjoint consecutive rank intervals. The lower half of
the binomial sum is exactly 2^(N−1), so no unused ranks remain.
Complementing the word reverses the pole and leaves the rank unchanged.

[CollectiveWires](CollectiveWires.lean) splits the k actual input bits
into two command bits, one flip bit and k−3 remainder bits. Its
numbering of the last block sends the all-false string to zero.
The two possible encodings of a blank have the same effect on the
work register. The word and command together determine the target pole.
The checked permutation retains the command, the flip and the remainder.
After taking the output relative to that pole, the word is precisely
`CollectiveLists.compress`. The theorem `physical` puts the permutation
matrix into one fixed machine with legal diagonal preparations and
proves the required rank relation on every basis input. The source's
k ≥ 4 supplies at least one compression bit. The wiring also makes
sense for k = 3, with a single remainder value and no compression.

### From the physical wash to both limits

[CollectiveDiagonal.tick](CollectiveDiagonal.lean) evaluates the full
matrix update on diagonal states. Splitting off one wire gives two
smaller diagonal blocks. The old wires act within each block and the
new wire mixes them with probabilities (1+q)/2 and (1−q)/2. Induction
gives the product law on all k+N bits, including the outgoing port.

[CollectiveStation](CollectiveStation.lean) repeats the same write bit
in the remote past. The limit under that constant command is a fixed
probability distribution. Append d blanks to obtain an actual echo.
Only after checking the full wash do we sum out the outgoing port.
The sum is one. Complementing both arguments preserves the flip law,
and complementing a word leaves its compression rank unchanged.
Hence the work distribution relative to the written pole is stationary
for compression followed by noise.

[CollectivePaths](CollectivePaths.lean) starts at the write and multiplies
the conditional probabilities of each new word. It proves the marginal
at every date, then reconstructs the physical readout. Each negative
majority flips the orientation for the next step. Two flips cancel.
This proves the odd-parity formula even when successive votes depend
on one another.

[CollectiveTrial.rates](CollectiveTrial.lean) uses the same device for
both writes and all d. Their last d letters agree. The event that a
majority of the work bits are false has probabilities 1−miss₁ and
miss₀. Their difference is at most half the sum of the absolute
differences of the full distributions, exactly the trace distance
in these diagonal states. This proves `supplies` for every k ≥ 3.
Taking d at each optimum now proves both limits for 0 < q, ε < 1.
The dependency check traces the final proof through the fixed past,
permutation, physical update, joint path law and observation bound.

From the repository root run

```sh
python research/frame/collective_rate.py --online
python -m pytest -q tests/test_collective_rate.py
python research/frame/check_read.py
```

The first command uses the GitHub CLI and Poppler. It can also take
`--pdf PATH` for the identical file. The digest and text matches locate
the edition. They cannot judge the argument. The rate calculation encloses
each of 1,024 summands on an integer grid of spacing 10⁻¹⁸ and bounds the
tail by two geometric series. At q=0.9 the rate lies strictly between
10.377738170 and 10.377738171. At q=0.5 it lies between 0.421097686
and 0.421097687. These are checks of the proposed limiting value.

## Outstanding review

The theorem about room and time must carry the same choice of loss,
observation and allowed continuation through both models. For the upper
proof this means checking the use of the common reserve inequality in
the block estimate. For the lower proof it means verifying where the
discarded rank bits go. The [synthesis requirements](synthesis.md)
still apply. An independent reviewer must check the derivations, the
scope of the open problem, subsequent literature and the matched
comparison. This report supplies no independent endorsement or priority
claim. It leaves ADVANCE, BREAKTHROUGH and RESERVOIR-READ open.
