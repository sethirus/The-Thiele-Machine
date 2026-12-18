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
  ([OutsideRoom.lean](OutsideRoom.lean)) and not joined to this file.
- Noise and quantum memory are not treated here.
- The sizes of the games still come from each game's own rule. What is
  new is that the rule is a premise about which moves are allowed
  ([opaque_registers.md](opaque_registers.md)).
- Neither edition prints any of this.
