# Lean checks for the book

From this directory, use the version of Lean in `lean-toolchain` and run
`lake build`. The manifest pins the library revisions. For each audited book theorem the build checks the complete list of assumptions
used by its proof. Lean reports propositional extensionality, classical choice
and quotient soundness. The pinned quantum library also emits warnings about
unfinished lemmas elsewhere in that library. If a book theorem relied on one
of those lemmas, its assumption list would include `sorryAx` and the check
would fail.

GitHub Actions builds with `CI=true`. In that mode Mathlib's `says` tactic
reruns a proof suggestion. In the pinned quantum library, the suggestion for
Sion's minimax theorem tries to simplify the goal, but the needed hypothesis
is `hu`. A second suggestion for the relative entropy of a state compared
with itself omits the hypothesis `hα`. The patch in this directory uses the
library's explicit `simp only` proofs, including those hypotheses. To reproduce the hosted build from
a fresh checkout, run these commands here.

```sh
lake exe cache get
git -C .lake/packages/quantumInfo apply "$PWD/quantumInfo-ci.patch"
CI=true lake build
```

`DomeArea.completed_patch` extends area preservation from Borel sets to the
Lebesgue completion. `DomeArea.join_patches` joins disjoint invariant branches
along a measurable partition. Both lemmas apply to an arbitrary measure.

For Norton’s dome, `DomeArea.covered` proves that the four coordinate branches
cover every nonzero-energy state. The two separation lemmas prove disjointness.
`DomeArea.energy_slices` gives the Tonelli calculation for measurable patches.

`DomeArea.by_energy` combines scalar substitution with Tonelli.
`DomeArea.flow_patch` transfers translation back to the physical patch.
`DomeArea.flow_image_measurable` also proves that its image is measurable in
the Lebesgue completion, including for infinite-area patches.

`DomeArea.dome_flow_area` applies both substitutions to the signed-clock
trajectories of the dome, covers all nonzero-energy states, and proves
ordinary planar area equality at every time.

`DomeArea.norton_dome` proves row 84b end to end in Lean. It defines the
equation of motion of the dome, proves energy conservation, the zero energy of
every motion through the summit at rest, the four exceptional curves and their
zero area, existence and uniqueness of the motion for all time from every
other start, and the two balls that meet at the summit and stay. The flow is
the time-`t` state of that unique motion; `DomeArea.flow_preserves_area`
feeds its trajectory identities to `DomeArea.dome_flow_area`.

`PhaseKraus.complete` and `PhaseKraus.entries` check the two Kraus operators
for a dephasing tick, including its action on off-diagonal entries.

For row 91b, `QuantumMemory.every_bit` identifies bit-by-bit pinching with
the complete memory record, including an untouched reference.
`QuantumMemory.decoded_ensemble` gives the normalized product states and
their weights after an arbitrary local decoder.
`QuantumMemory.entanglement_after_decoder` takes the infimum over all finite
product ensembles to give the entanglement bound. `QuantumMemory.other_site`
and `QuantumMemory.local_control` give the entropy comparisons used in the
matrix tick count. `QuantumMemory.comparison_after_decoder` uses the same
separable comparison for the decoded state and its binary measurement.
`QuantumMemory.sign_readout` gives the exact trace-distance readout.
The project uses the proved data-processing result in the pinned
[Lean-QuantumInfo library](https://github.com/Timeroot/Lean-QuantumInfo/tree/56e83a9288a3c616285038748e273b3c0e1a36bf).

`SealedMemory.sealed_memory` joins row 91b in Lean. It builds the run from
these channels: the box noise, unital controls between ticks and a return
channel at the end. `SealedMemory.rest_is_decoder` shows that the rest of the
run after any tick is a channel on the box alone. `SealedMemory.separable_score`
bounds the comparison's pass chance by `2⁻ᵏ`. The `TickBudget` file restates the
Coq layer count, tick count and binary readout bounds. The theorem proves the
tick gain, the `k`-pair bound and the one-pair lifetime bound for that run.
`SealedMemory.supplies` gives the bound on supplies for an enlarged sealed box.
The underlying theorem takes `SealedMemory.SingleSiteDial` as a premise.
[Site.all](../../../research/frame/Site.lean) proves it for every box,
reference and flip probability, including singular inputs.
[Linked.sealed_memory and Linked.supplies](../../../research/frame/Linked.lean)
apply it inside Lean. Coq's `single_site_entropy` provides a second check.
[The simulation](../../../research/frame/enlargement.md) matches
the entries and entropy units on paper. In Lean it checks the full
decoded state for a fixed schedule, including any work before the first
noise layer. It does not grant a controller an outside measurement
history. Check the scope of the printed schedule against this
restriction when reviewing MEMORY.

With the pinned library prepared, run from the repository root

```sh
(cd monograph/checks/lean && lake build ThieleBook.LastLayer)
python3 research/frame/check_two_budgets.py --site
python3 research/frame/check_enlargement.py
```

The replay starts with an empty directory for the six additional modules
and verifies the transitive axiom reports, including all three applications.

## The last noise layer

[RoomBudget](ThieleBook/RoomBudget.lean) proves the least allowance for every
finite walk, including a stop at the start. Its drawer example counts the
blank. Its entropy example subtracts any supplied room between layers and
retains the final wash allowance. The argument works at zero contraction
factor and requires a positive layer count.

[LastLayer](ThieleBook/LastLayer.lean) applies this to the actual channels.
`SealedMemory.one_pair_reserve` uses the measured Bell score. A unital
control is required only between layers. The proof takes the entropy ceiling
on the fully washed joint state immediately after the last noise. It divides
natural-log entropy by the natural logarithm of two to report bits.
The same replay checks `Linked.one_pair_reserve`. It applies this theorem
with `Site.all`, so the resulting bound needs no one-site premise.

## Which claims in the short paper does that check?

For [the single-site lemma](../../../research/papers/sealed_dephasing.tex)
take the two labels in [Site.site](../../../research/frame/Site.lean) to
be the two values of the chosen bit. Every other coordinate, including any
finite reference, is part of the row and column indices. For a dial
setting s between −1 and 1 inclusive take p = (1 − s)/2. This covers both
signs and both endpoints. By `Site.endpoints` the channel output is the
printed state at s. Washing again gives exactly the original wash by
`pinch_after_phase`. Dividing both sides by ln 2 changes the units to bits.

For the first theorem set k = 1 in
[Linked.sealed_memory](../../../research/frame/Linked.lean). The initial
state can be the output of the encoder with the safe untouched. The run
has a control after each noise layer. Use the identity after the last
layer and extend the control sequence by identities beyond the test
time. The decoder remains arbitrary. Use the product inequality in the
one-pair conclusion before dividing by anything. It covers T = 0 and
a fair flip, where a vanishes. The test probability F is already an
overlap squared. Taking its square root would change the entropy term.

The `--site` replay checks both results. The proof in
[both editions](../../dephasing_resolvent.tex) uses the same wash and
counts the gain after each noise layer.
[Boundary cases](../../../tests/test_sealed_paper.py) include an
entangled input with a three-dimensional reference and a shared coin
that defeats the ceiling when wire independence is dropped.

## Can any new state get in?

Run `python3 research/frame/check_chairs.py` from the repository root.
In [Chairs](../../../research/frame/Chairs.lean) the amount sent to YES
from each start is at least one for a YES start and at least zero
otherwise. Both totals are the number of YES places. So every lower
bound is met. The proof uses arbitrary real probabilities. The three
older [table results](../../../minimal/NoisyChairs.v) use rationals.
The separate strict entropy comparison in GibbsGap assumes positive
weights. It plays no part in the no-entry proof.

For row 91 take the linear equivalence to be the unitary. Its inverse
is then its adjoint. The inverse image of YES equals YES by finite
dimension and the trivial kernel. For a mixed state take the range
of its density matrix. It lies in YES precisely when every column
does. `Chairs.support` proves the equivalence before and after
conjugation, even for a general linear operator in place of the
density matrix. This uses the full field of complex numbers when
specialized to quantum states. The older
[orthogonal-complement check](../../../minimal/QuantumChairs.v)
works over the algebraic numbers.

These are the finite claims in the ledger. The separate propositions
in the specification also cover infinite spaces and other channels.

## How many places does a reset need?

Run `python3 research/frame/check_seats.py` to rebuild rows 92 and 96.
[The lower bound](../ch21_room.v) compares every two states reached
before the promised number of presses, even at different times.
Write M for the number of starts away from zero and L for those
already resting there. In [Seats](../../../research/frame/Seats.lean)
the state space has L places plus M rows of T+1. Its size is
L+M+TM, exactly N+T(N−L) when N=L+M. The last arrow points to the
first resting start if there is one. Otherwise it stays in the last
column, which already shows zero when T is positive. The exceptional
case of no presses, no resting starts and some moving starts gets
one extra target. With no starts at all the empty example suffices.
The theorem `bits` translates the state count for positive sizes
to a base-two logarithm. A finite state set admits an enumeration,
so the lower bound on list lengths applies. An infinite set already
has at least that many elements.

## Which entries fade?

For 91c run `python3 research/frame/check_entries.py` at the root.
[Entries](../../../research/frame/Entries.lean) starts with the channel
in SealedMemory. The row and column each carry a safe label and a
memory string. Only a difference in the strings counts. The sum
of squared sizes in a block with strings x and y gives its weight.
Use these weights, each paired with the number of differing bits,
in the [independent Coq calculation](../ch21_dephasing_share.v).
The five Lean results also prove the bound directly, including a
fair coin and zero starting weight. This sum measures squared sizes.
The entropy argument in 91b requires a separate proof.

## Cards and the pair

Rows 91d through 91j use the research proofs under
[research/frame](../../../research/frame). From the repository root,
with the same pinned toolchain and library, run

```sh
(cd monograph/checks/lean && lake build ThieleBook.LastLayer)
python3 research/frame/check_two_budgets.py
python3 research/frame/check_two_budgets.py --synthesis
python3 research/frame/check_orbits.py
python3 research/frame/check_duration.py
```

The first research command puts both sealed lifetime bounds in the
original channel model. The next checks the shared schedule. The
third checks the separate argument for commuting translates.

For 91j use `python3 research/frame/check_two_budgets.py --returns`.
It rebuilds the original lifetime proof and checks the score identity,
the worst-input guarantee and both lifetime inequalities for a single
fixed channel. No input description goes to the decoder.

The [last replay](../../../research/frame/check_duration.py) starts
empty and rebuilds the supply, width, million-day, card and duration
proofs in order. For a shorter run stop after the million-day theorem
with `python3 research/frame/check_masks.py` or after the implication
from reader to memory with `python3 research/frame/check_card_to_pair.py`.
All three commands include the integer calculations.

* [Million.bounds](../../../research/frame/Million.lean) proves the
  minimum card width and an interval for the minimum memory width.
* [Bill.least](../../../research/frame/Bill.lean) minimizes expected
  false alarms over whole schedules.
* [ProxyCard.copy](../../../research/frame/ProxyCard.lean) turns a
  fixed one-day experiment into a reader at the same width. Changing
  the flip probability requires no change to that reader.
* [WideGap.duration](../../../research/frame/WideGap.lean) proves
  the eventual difference in duration. [Summer](../../../research/frame/Summer.lean)
  checks the example at 21 places. These memories can reset wires
  between rounds. The sealed lifetime theorem allows no such supply.

The two experiments ask different questions of the final result.
None of these replays measures hardware speed or establishes priority.
