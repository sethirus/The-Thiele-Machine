# What the proof actually checks

A quantum wheel can have infinitely many pure states even when it has
only two independent directions. To decide how many directions suffice,
we need to know exactly what the customer gets to read and what the
builder gets to discard. The same issue comes up in each of rows 92e–i.

## 92e. Can a mixture slip through?

The earlier [Lean theorem](QuantumDesk.lean) asks for nested subspaces
and a linear isometry per button. A sensible objection is that a builder
should only have to get the label right on actual trials. Why promise
anything about superpositions the customer never prepares?

[KrausDesk.exact](KrausDesk.lean) removes the subspaces from the
customer's contract. Each button $a$ has $k_a$ linear operators $K_i$
on the **whole retained system** of label and wheel, allowing zero
operators for unused slots. Its completeness check is

$$\sum_i\langle K_i u,K_i v\rangle=\langle u,v\rangle
\quad\hbox{for every }u,v.$$

This is the matrix condition $\sum_i K_i^*K_i=I$. A press acts on a
density matrix by $\rho\mapsto\sum_i K_i\rho K_i^*$. The same operators
are used every time. The ticket is discarded before the next press.

Start with a permitted label and a common pure blank. For a given
button word, keep a separate, unnormalized vector $v_j$ for each
history of Kraus indices. At the next press replace each $v_j$ by
the vectors $K_i v_j$. Expanding the density update gives
$\rho=\sum_j v_j v_j^*$ by induction. The probability of any wrong
coordinate $p$ is $\sum_j |v_j(p)|^2$. It is zero exactly when every
summand vanishes. A history of probability zero contributes the zero
vector. There is no postselection.

This last sum explains why Lean checks support on the individual paths.
Lean formalizes the path statement, including the zero paths. The
density expansion above is the written translation. In particular the
formal theorem does not take a library density-matrix API as input.

* **From trials to spans.** At label $s$ span all vectors arriving
  there by time $t$. Linearity takes each span into the next span at the
  prescribed destination. Decompose any input into its label components
  and add. This proves the entire earlier subspace condition, including
  the superpositions, from the trials alone.
* **From spans to trials.** Read each ticket component of the isometry as
  a linear operator. The isometry gives completeness. Induction along
  every path gives the correct label. Thus the very same dimension is
  attainable, and the lower bound applies to every permitted channel.

The bound is on the number of Kraus operators needed per step, not the
number of branches with positive probability. It includes unitary moves
at one ticket and general finite channels with such a representation.
Feedback from a hidden environment, approximate output and a prescribed
action on coherent combinations of distinct inputs are separate models.

## 92f. Who gets to choose the distribution?

[DeskLoss.minimax](DeskLoss.lean) assumes a positive deadline, a
positive wheel size, a nonempty start set and at least one instruction.
Here the wiring is deterministic. The observer knows the button and
the new whole state. The adversary sees the wiring and can mix all
reachable ages before the deadline. The secret is the old whole
state. Two different histories arriving at the same old state count once.

The type called Hat specifies an output distribution and a conditional
distribution on each positive output's reachable preimages. Multiplying
the two weights gives an ordinary input distribution because the fibers
are disjoint. Conversely condition any input distribution on its positive
outputs. This explains the quantifiers in the theorem. If $K$ is the
least uniform ticket count that fits, some wiring limits every such
loss to $\log_2 K$ bits. Every wiring admits a preparation losing at
least that much. A known age, a fixed source distribution and a worst
loss summed over many steps all ask different questions. Heat needs a
physical process as well.

## 92g. Is the budget given in advance?

[DeskForever.real_test](DeskForever.lean) quantifies over the wheel
size. Clearing denominators may increase that size. For a supplied
budget, [FixedWheel.test](FixedWheel.lean) gives an exact finite
cutoff. The [arrival lists](growth/reserve.md) show that even a fractional
budget of three can hide an exponential integer requirement.
[ReserveGap](ReserveGap.lean) proves attainment and minimality for
the displayed integer inequalities. [ReserveDesk.gap](ReserveDesk.lean) proves the reduction and the
fractional bound directly. It quantifies over one fixed wiring for all
deadlines, including every allowed start and button word.

## 92h. How much does doubling buy?

[DeskRate.scaling](DeskRate.lean) multiplies every allowance by the
same positive integer. The starting allowances may differ. Lean uses
natural logarithms. After dividing by $\ln 2$, doubling removes one
bit per press from the limiting growth rate down to a floor of zero.
A zero rate alone leaves the polynomial degree undetermined.

[Degree.bounds](Degree.lean) checks a finite sufficient condition for
both sides of a degree estimate, including rounding and arbitrary
choices of button. [The certificate](growth/certificate.md) gives
the proof and its limits. [DeskCritical](DeskCritical.lean) proves
existence at zero rate. [DeskGrowth](DeskGrowth.lean) covers all
rates, with the same width and reachable spectral base and a degree
below the total number of places. It does not implement the separate
pole search in the research note.

## What was compared

I checked the pinned Lean-QuantumInfo source at revision
[56e83a9](https://github.com/Timeroot/Lean-QuantumInfo/tree/56e83a9288a3c616285038748e273b3c0e1a36bf/QuantumInfo/Finite/CPTPMap).
The trace-preserving sum in Unbundled.lean and the stacked isometry in
CPTP.lean use the same completeness condition. The latter's
exists_purify gives a dilation of a single channel. Here the optimization
is over retained dimensions for one fixed family of buttons through
every prefix, with a fresh bounded discard on each press.

That comparison establishes no publication priority. The unresolved
comparisons concern reversible automata with bounded word length,
sequential quantum dilations with a fresh discard, and growth of
nonnegative matrices with independent row choices. In particular a
comparison on the exponential rate alone cannot settle priority for
the polynomial degree or the rounded finite-horizon count.
