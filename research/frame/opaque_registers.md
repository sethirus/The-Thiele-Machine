# Registers that hold values whole

[OpaqueRegisters.v](OpaqueRegisters.v) gives the strip game's penny rule
a reason. It defines a register machine that works on the chain x0,
f(x0), f(f(x0)) and so on, and never looks inside a value. A register is
blank or holds the value at one index of the chain. The input x0 is
always at hand.

| Move | What it does | Price |
|---|---|---|
| Step | Put the value one step after a held value, or after the input, into a blank register | 0 |
| Unstep | Blank a register whose value is one step after a held value, or after the input | 0 |
| Copy | Put a held value into a blank register | 0 |
| Uncopy | Blank a register when another register holds the same value | 0 |
| Swap | Trade what two registers hold | 0 |
| Wipe | Blank a register whatever it holds | 1 |

A move whose condition fails changes nothing.

## What is proved

The board of a register state is the set of indices held. Nine results
replay closed under the global context
([check_opaque_registers.py](check_opaque_registers.py)).

| Result | What it says |
|---|---|
| `the_board_is_good` | The board of sp registers is a good board of the strip game with sp slots. |
| `a_free_move_is_at_most_one_free_penny_move` | A free register move leaves the board alone, or places or lifts one penny next to a held one. |
| `a_wipe_is_at_most_one_penny_move` | A wipe leaves the board alone, lifts one penny for free, or is one paid lift. |
| `a_program_is_a_penny_play` | A register program is a penny play with no more paid lifts than wipes, and the play meets every board the program meets. |
| `opaque_registers_stay_under_the_penny_wall` | With sp registers, from 2 up, and at most M wipes, no register ever holds an index above 2^sp − 1 + M·2^(sp−2). |
| `no_moment_of_a_program_passes_the_wall` | The same holds at every moment of the program. |
| `one_opaque_register_holds_only_the_first_value` | One register holds index 1 or nothing. |
| `a_penny_play_is_a_program` | A penny play is a register program of the same length with one wipe for each paid lift. |
| `opaque_registers_reach_the_penny_wall` | Some program with exactly M wipes holds index 2^sp − 1 + M·2^(sp−2). |

So the penny wall is the exact reach of any machine of this kind. Copies,
undoing copies and swaps do not help. The penny rule is what it means to
hold a value without looking inside it.

[test_opaque_registers.py](../../tests/test_opaque_registers.py) checks
the same reach by a search of every program for 2, 3 and 4 registers,
without Coq, and holds thirteen changed sources that must not compile.

## What this does not show

- The registers never mix two values. This is a reduction to the penny
  game, not a new bound.
- Registers that may add values reach farther. That is the register
  wall of ledger row T30b, with 89 ticks against 91 at five registers.
- A machine that may read the bits of a value has no wall of this kind.
  The three-bit programs in
  [Kept.lean](../uncomputation/algebraic/Kept.lean) compute a chain of
  any length in three one-bit registers with no wipe. Lange, McKenzie
  and Tapp (2000), cited in the book, simulate any computation reversibly
  in the same order of room, paying in time.
- For values of many bits, a wall can only hold with a bound on time or
  on the number of times the step is used. That problem is not
  addressed here.
