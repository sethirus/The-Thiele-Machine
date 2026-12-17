# Does each step of "What follows from it" follow from what it cites?

Yes, with the limits listed below. The remark `spec:thesis-consequences` in
the math specification assumes the thesis and draws consequences from six
earlier results. Two proof files state each of those deductions as a theorem
and prove it by calling the theorem already proved for the cited result:

* [ThesisConsequences.v](ThesisConsequences.v), in Coq 8.18, for the
  sentences that rest on `spec:noisy`, `spec:quantum` and
  `spec:thermal-floor`. Those results are proved in Coq.
* [ThesisConsequences.lean](ThesisConsequences.lean), in Lean 4 with the
  pinned Mathlib, for the sentences that rest on `spec:outside-room` and
  `spec:cooling-test`, and for the dimension of a tensor product. Those
  results are proved in Lean.

The thesis is a hypothesis in every theorem. Nothing here says it holds of
any system.

## Reading the replay

Run **python3 research/frame/check_thesis_consequences.py**. It compiles
the imported files and the two proof files from source in an empty folder,
prints what each theorem assumes, compares that with the lists in
[the script](check_thesis_consequences.py), rechecks the Coq objects with
coqchk, runs a few exact finite cases, and checks that every clause of the
remark has a theorem or a stated reason. On success the last line is
`X:thiele_machine_math_spec:spec:thesis-consequences`. It takes about two
minutes. The tests are in
[tests/test_thesis_consequences.py](../../tests/test_thesis_consequences.py).

The clause numbers r0 to r13 are those of the sentence-by-sentence reading
in [the collapse-models record](../papers/reviews/collapse_models/README.md).

## Sentence by sentence

| | Sentence | Theorem | Calls |
|---|---|---|---|
| r0 | (kind) shown, given the thesis, by the results cited; the collapse sentence cited | None. The citation needs a source review, which is the collapse-models record | |
| r1 | Assume the thesis. | None. It is the premise `keeps_even` for a table of chances, `unital` for a map on operators, and `F 1 = 1` in Lean | |
| r2 | By `spec:noisy`(a), entry into a closed YES set requires infinitely many YES states of the whole. | `entry_needs_infinite_yes`, `entry_needs_infinite_whole` (Coq) | `NoisyVisits.closed_finite` |
| r3 | By `spec:quantum`(c) entry into a permanent YES subspace likewise rules out a finite-dimensional whole. | `permanent_subspace_no_entry`, `permanent_entry_rules_out_finite` (Coq) | `QuantumVisits.channel_support`, `positive_unital_no_entry` |
| r4 | For a fixed finite carrier of the reading, the outside must therefore have unbounded room: two finite factors give a finite product (finite dimension for a tensor product). | `finite_product`, `fixed_carrier_infinite_outside` (Coq); `tensor_finite`, `outside_infinite_dimensional` (Lean) | r2; Mathlib `Module.finrank_tensorProduct` |
| r5 | The qualification about the carrier matters. | None. It announces r6 | |
| r6 | The bilateral shift in `spec:quantum`(b) can have all its room in the carrier itself and an outside of dimension one. | `shift_outside_of_dimension_one` (Coq) | `QuantumVisits.ladder_unitary`, `ladder_entry` |
| r7 | Where the whole step is one-to-one and the inside finish is fixed, `spec:outside-room` counts the outside finishes. | `outside_finishes` (Lean) | `Spread.outside` |
| r8 | Where the room is taken from a heat bath under the conditions of `spec:thermal-floor`, it costs at least k_BT per natural unit of the memory's entropy lost, on average. | `bath_room_costs_heat` (Coq) | `HeatFloorProof.heat_floor_doubly_stochastic` |
| r9 | What would contradict the thesis is a closed system whose step concentrates the even spread. | `concentrating_contradicts_thesis` (Coq); `even_mixture_test` (Lean) | `NoisyVisits.even_step` |
| r10 | For the proposed thermalizing collapse laws the test is whether the averaged dynamics changes the identity. | `even_mixture_test`, `even_mixture_rate` (Lean) for the test. That such laws have been proposed is cited and needs the source review | |
| r11 | In finite dimension convergence from the even mixture to a different thermal state suffices. | `convergence_suffices` (Lean) | `Cooling.limit` |
| r12 | A preferred temperature alone does not, by `spec:cooling-test`. | `equal_energies`, `preferred_temperature_alone`, `two_level_rates` (Lean) | `Cooling.imbalance` for unequal rates |
| r13 | An averaged equation fixing the evenly mixed state passes this particular test. | `fixing_passes`, `normal_jumps_pass` (Lean) | `Cooling.limit`, `Cooling.normal` |

## What each theorem says

**r2.** A step is a table of nonnegative chances whose rows sum to one.
Sums over an infinite set are least upper bounds of finite subsums, as in
NoisyVisits. If every column also sums to one, a set Y is closed, and some
chance leads from outside Y into Y, then no finite list holds exactly the
members of Y. Hence no finite list holds all the states either.

**r3.** The statement is in the coordinates of QuantumVisits. A list Y of
YES basis vectors and a list N of NO ones make up a basis. For a diagonal
input with weights a, `d a` is the diagonal of the output and `entry a` its
other entries. The record `channel` spells out what the remark leaves to
the word "step": linearity, positivity on each pair of coordinates, a
Hermitian output, trace preservation, and a YES that stays. With the
identity fixed as well, an input prepared in NO has zero YES weight and
zero entries in every YES row and column. So if such an input does reach
YES, no finite list N completes the basis.

**r4.** Counting form: if M and O each have a finite list of members, so
has M × O. With the conclusion of r2 and a finite carrier M, the outside O
has no finite list. Dimension form: for finite-dimensional M and O over a
field, the tensor product is finite-dimensional of dimension the product,
so a whole of infinite dimension with a finite-dimensional carrier has an
outside of infinite dimension.

**r6.** The whole is indexed by a carrier place in the integers and an
outside state drawn from a type with one member. The shift acts on the
carrier place alone. It has an inverse, keeps every squared norm, keeps YES
(zero at every place up to 0) inside YES, and sends the unit vector at
place 0, which is outside YES, to the unit vector at place 1, which is
inside. The integers have no finite list.

**r7.** For a one-to-one G on M × O and a set J of joint starts with one
inside finish, the outside finish is one-to-one on J, and the set of
outside finishes has as many members as J.

**r8.** For a memory and a thermal bath on finite lists of states and a
table on the joint states with rows and columns summing to one, the bath's
gain in mean energy is at least kT times the drop in the memory's entropy
in natural units.

**r9.** On a finite set, let q be one step from the even spread. Its
collision sum exceeds the even value 1/m exactly when the columns fail to
sum to one, and then its entropy is below the even value as well. For a
linear step on operators in dimension d, the even mixture I/d is fixed
exactly when the identity is.

**r10.** The even mixture has zero rate under a linear equation of motion
exactly when the identity has, and a linear step fixes one exactly when it
fixes the other.

**r11.** If the iterates of a linear step from the even mixture tend to
anything other than the even mixture, the step moves the identity. The
theorem does not use that the limit is thermal.

**r12.** With equal energies the thermal spread is even at every
temperature. The step that replaces every spread by the thermal spread at
temperature T then has that temperature as its preferred one, every spread
converges to it, and the even spread is fixed. For two levels with upward
rate a and downward rate b, the even population moves when a is below b
and stays when the rates are equal.

**r13.** If a step fixes the even mixture and its iterates from there
converge, the limit is the even mixture. An equation with normal jumps
sends the identity to zero.

## Limits

* **The citation.** The words "the proposed thermalizing collapse laws"
  and the kind line rest on Carlesso and five coauthors. No proof file can
  check that. It needs the source review.
* **r3 is in coordinates.** The theorem rules out a finite basis list on
  which the map is positive, trace preserving and unital and still enters
  YES. It does not define operators on an abstract Hilbert space, and it
  does not define a positive trace-preserving map in infinite dimension.
  The input is diagonal in a basis that may be chosen for that input, as in
  the proof of `spec:quantum`(c).
* **r3 with r4.** The Coq theorem for r3 speaks of basis lists. The Lean
  theorem for the tensor product speaks of modules. No single formal
  statement joins them. The step between them is that a basis of a tensor
  product is the set of pairs of basis vectors, which `finite_product`
  lists when both factors are finite.
* **r6 follows the existing file.** QuantumVisits treats the shift on
  coordinate sequences with squared norms as least upper bounds. It does
  not build the Hilbert space of square-summable sequences or its tensor
  product with a line. The outside of dimension one is the one-member type
  in the index.
* **r8 is the form for plain chances.** The quantum form of
  `spec:thermal-floor` is cited there and is not proved in these files. The
  variant with a driver is `heat_floor_driver_doubly_stochastic` in the
  same Coq file and is not repeated here.
* **r9 is for finitely many states.** On infinitely many states there is
  no even spread to concentrate, and a step can break the thesis in other
  ways, for example a one-to-one step that misses a state. For operators
  the theorem says that changing the even mixture is the same as changing
  the identity. That every state other than I/d is more concentrated than
  I/d is not among the imported theorems and is not proved here.
* **r10 and "closed".** The remark applies the test to a law taken as the
  law of an otherwise isolated system. That reading has no formal content.
* **r12.** `Cooling.lean` proves the two-level statement for unequal rates
  only. The example with equal energies is in the proof of
  `spec:cooling-test` on the page, and is proved here directly for spreads
  on finitely many states.

## Assumptions

No file declares an axiom and no proof is left open. Lean reports
`propext, Classical.choice, Quot.sound` for every theorem. Coq reports
`finite_product` closed under the global context. The other Coq theorems
depend on axioms of the Coq standard library that the cited theorems
already use: `ClassicalDedekindReals.sig_forall_dec`,
`FunctionalExtensionality.functional_extensionality_dep` and
`Classical_Prop.classic` in every case, with
`Description.constructive_definite_description` for the theorems that call
NoisyVisits or QuantumVisits on arbitrary sets, and
`ClassicalDedekindReals.sig_not_dec` for `concentrating_contradicts_thesis`
and `bath_room_costs_heat`.
