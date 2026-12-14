# How much can a supply of clean bits buy?

The [argument in both editions](../../monograph/phase_refill.tex)
asks for half a Bell pair after T independent phase-noise layers.
We can change the width before the run or clear a wire between layers.
These give us two different ways to supply a fresh place for a note.

Give me three voting wires for three days. I need room for two
two-bit notes, since I can leave the third note to the decoder.
If I have three spare wires I can save the whole first note.
For the second note I save one bit and reset one. The two halves
of that note have the same status as far as the answer is concerned.
At fixed flips neither half depends on which way the vote went.

## What is charged

Keep the safe in the joint table throughout. If a spare wire is
already uniformly random and independent, clearing it removes one
bit of entropy. If it is half of a perfect Bell pair with the safe,
clearing it leaves a fair bit in the safe and a pure zero. The joint
entropy **increases** by one bit. Both operations use one reset.
The [two cases](../../tests/test_phase_refill.py) distinguish the
number of deliveries from the signed entropy change.

[Refill](Refill.lean) separates the two sums. At positive time and a
Bell score strictly above a half, the actual rises through noise
must pay for the drops in negative mass. This uses Joined.payment
and TwoBudgets.logarithmic, just as for the sealed memory. It
replaces the previous sum over whole ticks with the sum across the
noise layers only. The proof never invokes preservation of the
uniform state by a controller. It applies even when a controller
can extract as much entropy as a channel acting on the box alone
permits. A noiseless record retained outside the box would violate
the model.

[Delivery](Delivery.lean) is where the single-wire price enters.
Work permits any finite sequence of unital operations on the box
and replacements of a wire by a pure qubit. Relabelling to single
out that wire keeps the safe unchanged. The before and after
states have the same remaining margin. Subadditivity on the first
and the entropy triangle inequality on the second bound the drop
by ln 2. The fully quantified bound Delivery.bills keeps both
terms under the minimum. Rearranging gives the two inequalities
on the page. Taking the identity after the last noise step counts
zero resets there.

For example, a promise of ten clean wires per tick and an initial
T wires would give at most 11 + 1/T after dividing the second bill
by T. Its other side grows like ln T. This rules out such a promise
for arbitrarily long runs at any fixed admissible noise and target.
It makes no estimate of the first time the promise fails.

## Status and replication

Build ThieleBook.LastLayer with Lake in monograph/checks/lean.
From the project root run
`python3 research/frame/check_refill.py` for the finite inequalities.
The checker pins the exact axiom list for each proof. Only propositional
extensionality, classical choice and quotient soundness appear. Two
reports use a proper subset. No numerical fit enters.
The companion test runs all five choices of spare room from zero
through four in the three-day example. It propagates both indices of
the joint state, traces out every reset wire and checks the final
coherence and Bell probability against the independent parity formula.

Run `python3 research/frame/check_refill.py --votes` to check
the second calculation. [NoteRoom](NoteRoom.lean) numbers the note
bits across all but the final round. With w bits per note and s
spares, position i of note j goes to jw+i if that address is below
s. Otherwise we owe a reset. This gives exactly
max(0, (T−1)w−s) resets. Use w = l−1 and s = n−l.
[NoteSwap](NoteSwap.lean) checks the permutation, the blank positions
after it and the sequence of individual replacements clearing the
suffix. This includes the cases w = 0 and s = 0.
[NextVote](NextVote.lean) proves the final success probability when
each good word in a round becomes a fresh codeword on the same input
and the unused reserve stays blank. It charges every bad vote in full.

## Following the actual channels

Run `python3 research/frame/check_refill.py --both` to build the
whole proof from source in one directory. The two shorter runs
above check parts of it. The combined test expects 184 reports from
45 modules, including these steps.

* [NoteWire](NoteWire.lean) isolates a specified digit by the same
  relabelling for every possible note. [OneReset](OneReset.lean)
  traces out that digit, inserts a zero and checks the result on
  **both** matrix indices, including the safe. At fixed flips the
  old digit is the same for the two directions of the vote. A reset
  would remove the cross term if those digits differed.
* [ClearNote](ClearNote.lean) requires a circuit made of unital
  channels and specified resets. This is stronger than picking,
  for each input, some sequence that happens to implement the
  right output there. The proof chooses one circuit before the
  input and proves that a suffix of length r costs exactly r resets
  in that circuit. Each relabelling of wires is a basis permutation.
  It can be undone on the same wires.
* [SaveNote](SaveNote.lean) names the blank note by the all-zero
  word. A unitary unpacks the vote and swaps the available spare
  digits into the note. The circuit clears the suffix and packs
  the vote again. Its choice of addresses depends on time, width
  and vote length alone. The channel equality on every good word
  holds on all input matrices.
* [RefillRun](RefillRun.lean) chooses these circuits before the
  run, leaves the last vote to the decoder and checks the total
  bill. For any odd l, positive T, n ≥ l and n+r ≥ 1+T(l−1),
  the score is at least one minus T times the majority error.
  This covers a single vote, one voter and no spare places.
* [Length](Length.lean) takes the least positive odd integer above
  or equal to the real threshold. The difference is strictly less
  than two, including when one voter suffices.
  [RefillSize.order](RefillSize.lean) chooses positive constants
  c, C and a starting time using only p and δ. For every T after
  that time, success requires n+1 ≥ c ln T and
  n+1+r ≥ c T ln T. If n ≥ C ln T and n+r ≥ C T ln T the
  specified voter succeeds. The extra one in the necessary bounds
  counts the safe. It is never lent to the voter.

The [finite comparison](comparison.md#can-i-buy-one-tick-per-wire-by-refilling-the-box)
uses the earlier reset estimate under the same phase noise.
The direct entropy argument does not simulate a whole reset schedule
inside a larger sealed system. That separate obligation remains under
MEMORY.

The comparison with replenished memory under noise in every direction
must keep the channel fixed. In this model an unused zero survives an
arbitrary number of ticks. A fully depolarizing component can disturb
even such a waiting zero. A common order in T alone cannot establish
equivalence, priority or an advance over earlier work.

## Checking the last place

Three voters voting twice need two blank note positions between
votes. Four wires give the voter just one spare. Even the four
good histories of the first vote (no flip or one of three flips)
give four different notes, so a single binary spare cannot hold
them all while the three voting positions start afresh. With no
resets, dropping the 1 from 1 + T(l−1) would let this case through.
In a separate copy of NoteRoom changing the right side of the
equivalence in enough to T(l−1) ≤ n+r broke the proof. This is a
check on that particular voter. It says nothing about the best
circuit with four wires.

The full replay checked all 184 reports including the fixed channel
on every good word. The two orders apply for fixed p and δ strictly
between zero and a half, with the starting time and both constants
allowed to depend on them. RefillSize.order quantifies over both
budgets after fixing the constants. A positive constant lower bound
for n+1 also gives one for n at large times by halving the constant.
The same argument removes the extra one from the total supply.
