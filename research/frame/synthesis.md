# What would the next calculation gain?

I give you a photograph of the board. You hand me a slip with just a
few numbers. I throw the photograph away. Tomorrow someone asks whether
the calculation can be finished with six places. Did we just make a
mistake?

It depends on the question. A pair of fixed, independent lists of
loads can be scheduled from their hills. For a return trip to a
particular board, the same number of occupied places can hide a
different set of legal moves. The [photograph example](../../monograph/tree_labels.tex)
and the [scheduling proof](../../monograph/tree_plan.tex) give opposite
answers for specific reasons. This is the test for a useful synthesis.
What exactly may I discard, and what later decision can I still make?

## The two requirements for completion

These are additional requirements. Both are open. The register in
[PROJECT_INDEX.md](../../PROJECT_INDEX.md#tier-1) fixes their scope.

1. **SYNTHESIS.** State a common theorem before specializing it. Give
   the map from each of at least two distinct models to its objects,
   legal actions, observations, continuations, resource and return
   condition. Prove the maps preserve everything the deduction uses.
   Derive a nontrivial quantitative restriction in each model, including
   the cases where the shared restriction is tight or insufficient.
   Exhibit a pair that the weaker description confuses and a consequence
   it can no longer justify. Show exactly where the common theorem is
   used. Assuming the target inequalities separately and adding them
   up would leave the central work undone.
2. **BREAKTHROUGH.** Use that synthesis to settle a documented hard open
   problem or to make and confirm a discriminating new physical prediction.
   Show what changes for a calculation or experiment someone could run.
   Prove the mathematical claim in both editions and replay its formal
   verification. Establish the comparison separately under **ADVANCE**.
   An unsuccessful approach can close a subsidiary conjecture. It leaves
   this positive obligation open.

**ADVANCE** records the evidence for the second result. For a mathematical
resolution, preserve the original question and pinpoint its assumptions
in dated primary sources. Check subsequent work through the review date,
compare the strongest relevant results on identical terms, and include
an independent derivation or verification that can expose an error in the
comparison. A priority search can document what it found, never certify
that nobody else has had the idea. For a physical result, state competing
predictions, controls, uncertainties and a decision rule before collecting
data. Require a real observation that separates them, raw records and
independent replication. Report confounders and unsuccessful tests. Equal
predictions, missing observations and inconclusive measurements leave this
route open. No route can establish future influence by decree.

## First test of the connection

A penny on a spot stands for a stored intermediate answer. Reversible
pebbling asks when its inputs let us compute or undo it. Uncomputation
is how we free working space by undoing calculations. If two boards
receive the same short description and a later move distinguishes them,
we need to distinguish them in the description too. This is a reason
for abstraction refinement. Hiding a bit in a drawing costs no heat
by itself. Landauer's erasure bound concerns a physical reset under
specified conditions.

The existing [reserve proof](RoomBudget.v) gives an exact starting
point. An allowance must cover the cost of stopping now. It must also
cover every legal next step plus the allowance after it. Repeated
substitution covers any finite route. Conversely if route costs from
each state are bounded above, take their least upper bound. Every route
from a successor can be prefixed by the step to it, so these bounds
satisfy the local rule and are the least possible. This settles the
accounting rule. It does not tell us the loss forced on any given step.

In a sealed quantum memory the distinction to keep is whether a stored
half of an entangled pair can still pass the final joint test. The
[current proof](../papers/sealed_dephasing.tex) charges each independent
phase-noise layer against the finite entropy allowance. The term for
stopping keeps the last layer honest. An open target is to determine
the asymptotic lifetime at fixed noise and target fidelity. Compare the
linear ceiling and the proposed scale of n divided by log n under the
same controls. Verify the literature and the attainable direction
separately. A better constant in one example would leave this gap open.

A useful attack is to price the loss of recoverability **over a whole
run**. For example, move a candidate decoder back one step by composing
it with that step. The best attainable success probability before the
step cannot be lower than after it. Its successive drops therefore sum
to at most the initial success minus the required final success.
A lower bound on each drop in terms of that step's entropy expense
would couple two finite budgets. The final test repeated on the same
state is a single observation. Treating it as independent evidence of
a new failure at every step would give a spurious improvement. Any
proposed one-step bound must survive redundant encodings, mixed states
and changes of basis. No such bound is assumed here.

The [phase-orbit draft](phase_orbits.md) tries a different measure of
recoverability, the negative mass of a partially transposed state. It
derives a loss estimate for a restricted class by moving a classical
binary-noise argument onto quantum spectral projections. Its example
on two memory qubits explains why the common basis cannot be assumed.
The restricted result and unrestricted lifetime are separate targets.
