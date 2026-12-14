# Two finite budgets for a sealed phase memory

## Which bound applies to which box?

The first attempt below assumes that the sign translates commute.
Its proposed coupling and spectral proof have their own review under
PHASE-ORBITS. The two-wire counterexample at the end shows why that
argument alone cannot cover arbitrary encoders.

**PHASE-GENERAL** uses a different proof. The [text in both editions](../../monograph/phase_lifetime.tex)
and [formal statement](Lifetime.lean) treat all encoders into the box
and all intermediate channels fixing the uniform state. Hold the
independent phase flip probability and target in the open intervals
below fixed as n grows. For large enough n the best duration is between
positive constants times n/ln n, both for unitary controls alone and
for the larger class. The same construction works in both classes.
No controller has extra persistent memory. A final control in the
formal run can be folded into the decoder. For the converse convention
take that control to be the identity.

The [comparison](Uniform.lean) and [two retained parts](Charge.lean)
replace the shared eigenbasis. They also avoid assuming the two sign
parts of the partial transpose are bounded above in matrix order by
the original box marginal. Both mistakes would matter to the price
of the next tick. See [scope and replay](synthesis.md#matching-lifetimes).
A proof of this order does not establish priority.

## Earlier restricted argument

Take the [sealed memory experiment](../papers/sealed_dephasing.tex).
Fix a phase flip probability 0 < p < 1/2 and a required final Bell overlap
1/2 + δ with 0 < δ < 1/2. Use natural logarithms here. Allow arbitrary
unital controls on n noisy qubits Q between independent layers, with one
isolated reference qubit R and no fresh pure inputs. Write X for the
partial transpose on R of the joint state just before a noise layer.
Require at **each** such time that the operators Z^x X Z^x for all
binary strings x commute pairwise. Here Z^x applies Z precisely in the
positions marked by x. The common eigenbasis may change between layers.

In this class the proposed optimal lifetime is of order n / log n. The
upper argument also works if only a fixed positive fraction of layers
obey the condition. The lower construction can use unitaries alone.

## The classical step

On a d-bit cube let U be uniform. Given an input with distribution P,
flip each bit independently with probability p to obtain Y. For any set
A of uniform measure at least half, the proposed inequality is

    Pr[Y in A] >= exp(-K (D(P || U) + ln 2)),     K = ln(2/p) / p².

D is relative entropy in nats. First take one bit. Let J be the joint
law of a fair input and noisy output. Couple any desired input and
output biases a,b (probability of 1 minus 1/2) as follows. If
|a|+|b| <= p, use the four probabilities

    J(i,j) + ((2i-1)a + (2j-1)b)/2.

Each is nonnegative since the least cell of J is p/2. The row and column
sums are the desired probabilities. Using ln t <= t-1, the divergence
to J is at most the sum of squared changes divided by the old cell
probabilities, hence at most 2(a²+b²)/p. The two marginal divergences
from fair sum to at least 2(a²+b²), since binary divergence has second
derivative at least four and minimum zero at half. If |a|+|b| > p,
use independent marginals. Their sum of divergences exceeds p² and
the joint divergence to J is at most ln(2/p). Thus in both cases the
joint divergence is at most K times the sum of marginal divergences.

For two cube distributions P and B, couple successive bits using this
rule for the two next-bit laws given their own prefixes. Zero-probability
prefixes are never visited. The marginals are P and B by induction.
The chain rule applied to the product of the reference pairs J bounds
the divergence by K times D(P || U) + K times D(B || U).
Factoring instead at the entire input subtracts D(P || U) and leaves
the mean divergence of the conditional output from the true channel.
Take B uniform on A. Under this coupling the output belongs to A
surely. Comparing just this event with the true channel on P bounds
minus the logarithm of its true probability by that mean divergence.
Dropping the subtracted nonnegative term gives the claim.

The same result holds on every transitive orbit of the cube group
acting by permutations. Lift an input atom to the uniform distribution
on its preimages under the orbit map from the cube. All fibers have
the same size, so divergence from uniform is unchanged. The pullback
of A has the same uniform measure. The group action gives the same
noisy output after projecting back.

## Losing the ability to recover the pair

Use the sum m of the absolute values of negative eigenvalues of X,
often called negativity. Since Tr X = 1 this is (||X||₁ - 1)/2.
It cannot increase in any channel on Q. Partial transpose on R
commutes with that channel, and applying a positive trace-preserving
map to the positive and negative parts gives the trace norm bound by
the triangle inequality. Initially m <= 1/2 from the Bell pair.
Finally F <= (1 + 2m)/2 since the partially transposed Bell projector
is half the swap. Thus m >= δ throughout and all its drops together
cost at most 1/2.

Take the joint spectral projections of the commuting family at one
layer. Group equal joint eigenvalues, so conjugation by Z^x permutes
the projections. Each orbit has equal ranks within it. The signed
weight of a projection is the trace of X on it. Since X is scalar
there, its negative mass is exactly the negative part of this weight.
The noisy channel mixes these weights by the cube action. Averaging
over the full group dephases Q completely. The result is positive
because each diagonal Q block is the transpose of a positive matrix
on R. Consequently on each orbit the total positive weight b is at
least the total negative mass a.

On an orbit with a > 0, normalize the two parts to probability laws
P+ and P-. Write A for the set of projections with negative weight
after the noise. The drop of negative mass on this orbit is exactly

    a Pr[Y outside A | P-] + b Pr[Y in A | P+].

Either A or its complement has uniform measure at least half.
Applying the classical result to the corresponding term bounds this
drop below by a exp(-K (D+ + D- + ln 2)), with divergences taken from
uniform on that orbit.

## Paying for the bias

Let ρ be the joint state, E the complete phase wash on Q and
C = S(Eρ) - S(ρ) = D(ρ || Eρ). Use the auxiliary state
B = I_R/2 tensor ρ_Q. For a qubit the identity

    X = I_R tensor ρ_Q - (Y_R tensor I) ρ (Y_R tensor I)

follows by checking the four R blocks, with Y the Pauli matrix.
Hence X <= 2B. Conjugating X by Y_R gives I_R tensor ρ_Q minus ρ,
so this upper inequality alone does **not** imply the opposite one.
For the latter use ρ <= 2 I_R tensor ρ_Q. For a pure state this follows
by writing its at most two Schmidt terms, bounding the squared overlap
by twice the sum of their squared overlaps, and enlarging the reference
projectors to I_R. Sum over a pure-state decomposition for mixed ρ.
This proves -2B <= X <= 2B.

Measure B with the joint projections and call its law Q₀. Every
absolute signed weight is at most twice its Q₀ probability. The law
on EB is the orbitwise uniformization of Q₀. By data processing,
first discarding R, then adjoining the fair qubit and measuring,

    sum over orbits o of Q₀(o) D(Q₀ conditional on o || uniform on o) <= C.

Given an atom with nonzero Q₀ probability q and signed weight w,
assign a label with probability |w|/(2q), recording the sign.
Otherwise give a third label for unused mass. Conditioned on orbit
and sign we now have exactly P+ or P-. Revealing a three-valued
label lowers conditional entropy by at most ln 3. Equivalently the
average divergence from orbitwise uniform increases by at most ln 3,
since the mean log orbit size is unchanged. Dropping unused terms gives

    sum over orbits of (a D- + b D+) <= 2(C + ln 3).

Use b >= a and Jensen's inequality with weights a/m. The loss in
this layer is at least

    m exp(-K (2(C + ln 3)/m + ln 2))
    >= δ exp(-K (2(C + ln 3)/δ + ln 2)).

## Adding the bills

The staircase estimate in the memory paper gives entropy gain at least
λ C in each layer with λ = 4p(1-p). Unital controls cannot decrease
entropy. Hence the sum of C over any t qualifying layers is at most
(n+1) ln 2 / λ. Jensen again yields, for t > 0,

    1/2 >= t A exp(-B (n+1)/t),
    A = δ exp(-K (2 ln 3 / δ + ln 2)),   B = 2 K ln 2 / (δ λ).

Thus t ln(2 A t) <= B(n+1). For t >= sqrt(n) and n sufficiently
large the logarithm is at least (ln n)/4. Smaller t already have
the claimed order bound. This is an upper bound on qualifying layers
only. The sign calculation has no justification in a common basis
for general noncommuting translates.

## Matching the scale

Set aside t disjoint odd-length blocks of length r, using n >= tr
qubits. Unused blocks wait in the all-zero computational basis and
survive phase errors untouched. In each round encode the current
qubit by mapping its two X eigenvectors to the corresponding constant
X-basis strings of length r. The first encoding prepares the first
block. Later encodings can use a swap with a new zero wire.
A phase flip acts as a bit flip in this basis. Decode each string
reversibly to its majority and the minority positions, keeping all
r-1 syndrome wires. There are exactly 2^(r-1) minority patterns,
one per complementary pair. The syndrome is independent of the
input for each error pattern. Use the decoded bit as the next input.
No old wire is reset. Old wires are left alone.

An error at a round has probability at most (2 sqrt(p(1-p)))^r by
applying Markov's inequality to ((1-p)/p) raised to the number of
flips beyond r/2. Choose the next odd r large enough that this
bound is at most (1/2 - δ)/n. Then r = O(log n) and t = floor(n/r)
rounds have total failure probability at most 1/2 - δ by the union
bound. Absence of errors gives the original Bell pair.

Check the commutation hypothesis as well. Encode the old syndrome in
the computational basis so it remains a classical record under later
phase flips. Conditional on that record, any accumulated logical
error is either identity or Z. In the real X basis on R and active
block, the joint state is a mixture of Bell pairs on the two basis
vectors labelled by a string and its complement. Partial transposition
keeps these states diagonal in the four Bell vectors for that pair
(the transpose swaps the two crossed matrix elements). Translating
strings by a phase pattern permutes complementary pairs and their
Bell vectors. All translates are thus diagonal in that same basis
within each classical record block. This proves the required condition
before each noise layer. The decoder can output in the X basis and
store the syndrome in the computational basis by a single unitary.

## Why the restriction needs its own line

Use one reference qubit and two memory qubits. In the real X basis on
the memory, encode the two logical states by |00> and (|01> + |10>)/√2.
These are orthogonal, so the encoded Bell state has amplitudes
1/√2, 1/2, 1/2 at indices 0, 5, 6 with R most significant. Let W
flip the last memory label, a physical Z. For X as above, Y = W X W,
the (0,5) entry of XY is (1/2)(1/(2√2)) through index 0.
The (0,5) entry of YX is (1/(2√2))(1/4) through index 5. Thus even at maximum entanglement
a legal encoding can violate the joint diagonalization condition.
This obstructs the proof method. It gives no longer-lived memory.

[Boundary checks](../../tests/test_phase_orbits.py) exercise the coupling,
the Bell blocks, the operator inequalities and the noncommuting example.
None checks an asymptotic theorem.
