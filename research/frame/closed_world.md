# The closed world first

The definition in Chapter 0 starts with any moves, then adds a reading
that stays and a price written on the card. [Closed.v](Closed.v) runs
the other way. It starts with a world that loses nothing and derives the
definition. Seven results replay closed under the global context
([check_closed.py](check_closed.py)), with no assumption declared.

| Result | What it says |
|---|---|
| `a_closed_world_settles_nothing` | A finite world in which no move sends two states to one never raises a reading that stays. |
| `a_finite_lossless_whole_does_not_merge` | Put a machine beside a finite outside. If the whole loses nothing anywhere and the machine sees only its own step, the machine's move is one to one too. A finite closed whole has no room for a merge. |
| `blank_room_covers_the_merge` | If the outside starts blank and the whole loses nothing from there, the outside has at least as many states as the most states the machine's move sends to one. |
| `a_rise_needs_two_blank_outside_states` | A move that raises the reading needs at least two such outside states. |
| `fresh_room_is_enough` | Blank room of exactly that size is enough: write a numbered ticket at each press. |
| `every_machine_is_part_of_a_lossless_world` | With an endless outside, every move of a finite machine is the visible part of a move that loses nothing. |
| `the_definition_follows_from_the_world` | A finite machine whose reading stays and somewhere rises is a Thiele machine at its table's price. Every move that raises its reading needs two outside states. It is not closed and lossless. |

So the order is:

1. A closed finite world that loses nothing settles nothing.
2. A part that settles something is open. Either the rest of the world
   is endless, or the part writes into blank room.
3. The least blank room for one press is the most states the press sends
   to one. Nobody chooses it.
4. Seen from inside, such a part is a Thiele machine. The price on the
   card in Chapter 0 is the floor of that room.

[test_closed.py](../../tests/test_closed.py) checks two of these without
Coq. For every move on up to four states, the least blank room is the
most states sent to one. For moves on two and three states beside an
outside of one or two states, a lossless whole exists exactly when the
move is one to one.

## What this does not show

- The physics underneath is Landauer's and Bennett's. Writing the lost
  states into an outside that starts blank is Bennett's history tape and
  the garbage wires of reversible circuits. In quantum theory the same
  picture is Stinespring's dilation. These were not reread for this
  note, so no comparison with them is claimed.
- The results are for finite machines and for one press. The room law
  of row 92d, for every string of presses, is proved in Lean
  ([OutsideRoom.lean](OutsideRoom.lean)). [OnePress.lean](OnePress.lean)
  joins its first press to the ticket count here: started from every
  state, with one press and one row of outside room, the law holds
  exactly when no button sends more states to one state than it has
  ticket choices (`one_press_needs_the_fan`, Lean's standard axioms only,
  replayed by [check_one_press.py](check_one_press.py)). That is the
  count `the_tickets_a_press_needs` proves in Forced.v. The two are in
  different provers, so the match is between statements, not one formal
  proof.
- Noise and quantum steps are joined in the next section. The quantum
  memory lifetimes worked out in the first part of *Workings* are not.
- The sizes of the games still come from each game's own rule. What is
  new is that the rule is a premise about which moves are allowed
  ([opaque_registers.md](opaque_registers.md)).
- Both editions print this: the book in the appendix section "Where the price comes from" and ledger rows P28, P28b and P28e; the spec as Propositions `spec:closed-world`, `spec:tickets` and `spec:closed-noisy`.

## With noise, and with quantum steps

[ClosedNoisy.v](ClosedNoisy.v) shows that the closed world of this note,
the noisy closed world of the spec and the quantum one are one theorem
seen three ways. Five results replay ([check_closed_noisy.py](check_closed_noisy.py)).
They use the standard library's axioms for the real numbers and
classical logic, the same ones the cited noisy and quantum theorems use.

| Result | What it says |
|---|---|
| `a_lossless_move_is_a_step` | The table of any move, 1 where it goes and 0 elsewhere, is a table of chances: every row sums to one. |
| `a_lossless_move_keeps_even` | If the move loses nothing, every column sums to one too. The even spread stays even. |
| `a_lossless_move_cannot_raise` | Through the spec's noisy theorem (`entry_needs_infinite_yes` in [ThesisConsequences.v](ThesisConsequences.v)): in a finite world whose reading stays, a move that loses nothing never raises the reading. |
| `the_closed_world_through_noise` | So the first result of Closed.v follows from the noisy theorem. |
| `a_table_is_a_diagonal_channel` | A table of chances on a finite set gives a linear, positive, unital map from diagonal inputs to the weight on a part. The quantum theorem (`positive_unital_no_entry` in [QuantumVisits.v](QuantumVisits.v)) then forbids entry into a part that is never left. So the noisy theorem on a finite set follows from the quantum one. |

So the chain runs: a world that loses nothing is the 0/1 case of a world
whose chances keep the even spread, and that is the diagonal case of a
quantum step that keeps the identity. In each, a closed finite world
settles nothing. [test_closed_noisy.py](../../tests/test_closed_noisy.py)
checks without Coq that the 0/1 tables keeping the even spread are
exactly those of moves that lose nothing (every move on up to four
states), and that small tables keeping the even spread never enter a
part they never leave.

The quantum theorem here is the coordinate statement of QuantumVisits.v.
How long a sealed quantum memory keeps a distinction (the first part of *Workings*) is a
different question, about how fast, not whether, and is not joined.

## A memory, the right way up

[CopyMemory.v](CopyMemory.v) puts the simplest memory in this picture: one bit
kept as three copies, with noise that flips copies. Eight results replay
closed under the global context ([check_copy_memory.py](check_copy_memory.py)).

| Result | What it says |
|---|---|
| `noise_on_the_whole_is_lossless` | The copies beside the outside bits that flip them lose nothing together. Noise is the outside coming in, not a loss. |
| `noise_hides_the_start` | Seen alone, any two starting copies can end the same for some noise. |
| `the_stored_bit_does_not_stay` | The bit read by majority can fall and can rise. So a memory is not a Thiele machine: its reading does not stay. |
| `correction_sends_four_to_one` | Setting all copies to the majority sends four states to one, which is two bits. |
| `correction_needs_four_blank_outside_states` | By `blank_room_covers_the_merge`, each correction needs four blank outside states. |
| `four_blank_outside_states_are_enough` | By `fresh_room_is_enough`, four are enough. |
| `correction_repairs_one_flip` | Correction returns the stored bit after any one flip. |
| `two_flips_are_beyond_one_correction` | Two flips turn it into the other bit. |

So a memory fits the closed world without renaming anything. Noise
brings the outside in. Keeping the bit is a merge, and the merge needs
blank room from outside at every round: two bits for three copies, the
same two bits the code's two parity checks hold.
[test_copy_memory.py](../../tests/test_copy_memory.py) checks without Coq that n
copies need n − 1 bits a round for n = 1, 3, 5 and 7.

This is a classical memory with one round of correction. The quantum
memory bounds of the first part of *Workings*, the sealed box and the box with supplies,
are proved in Lean on their own terms and are not joined to this file.
