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
Each named result must report only propositional extensionality,
classical choice and quotient soundness. No numerical fit enters.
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

The attaining protocol still needs a full channel proof. The sealed
protocol stores every note and proves the zero-reset case. An actual
stream of partly saved notes must also be followed through the unitary
change of basis, each permitted reset and the final measurement.
The direct entropy argument does not simulate a whole reset schedule
inside a larger sealed system. That separate obligation remains under
MEMORY.

The comparison with replenished memory under noise in every direction
must keep the channel fixed. In this model an unused zero survives an
arbitrary number of ticks. A fully depolarizing component can disturb
even such a waiting zero. A common order in T alone cannot establish
equivalence, priority or an advance over earlier work.
