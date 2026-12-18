# The price a machine's own table forces

The definition of a Thiele machine asks for a price of at least 1 on any
instruction that can raise the reading. The number is written on the
card by hand (ledger row P20 calls it chosen). Chapter 0 proves
something different about the point: its closing move sends two
different states to one, and keeping that difference takes one bit of
room outside (rows P10, P13, P18 and P19b).

[Forced.v](Forced.v) takes the price off the card and reads it from the
table. A move that sends two different states to one state costs 1. A
move that never does costs 0. Nine results replay closed under the
global context ([check_forced.py](check_forced.py)).

## What is proved

| Result | What it says |
|---|---|
| `a_kept_rising_reading_is_enough` | A finite machine whose reading stays and somewhere rises is a Thiele machine at the table's price. No price is supplied. |
| `forced_is_the_least_price` | A price list covers every merge exactly when it is at least the table's price on every move. |
| `the_card_covers_the_table_on_rises` | In any finite Thiele machine, a move that raises the reading has table price 1 and card price at least 1. |
| `the_toll_lets_a_wipe_go_free` | A Thiele machine with a move that merges two states, raises nothing, and costs 0 on the card. |
| `the_table_prices_the_wipe` | The table prices that wipe at 1, the same as the keeping move. |
| `the_point_needs_no_price_on_its_card` | The point with 0 written on both closing moves is a Thiele machine at the table's price, and the table prices each closing at 1. |
| `with_the_card_as_written_the_point_is_not_one` | With 0 on the card and the definition as it stands, the same point is not a Thiele machine. |
| `a_rise_with_no_merge_takes_a_new_place` | With no bound on room: if a move raises the reading and merges nothing, no two presses of it land on the same state. |
| `the_clock_takes_a_new_place_every_tick` | A counter is the example. Its reading rises at every tick, it merges nothing, and it never reuses a number. |

## What this changes

The toll in the definition prices a rise. The table prices a merge. In
finite room every rise is a merge, so the table's price is a toll. The
converse fails: a wipe of scratch work is a merge that raises nothing,
and the definition lets it go free. Part III charges for such wipes
with marks, as a second kind of charge. At the table's price the mark
and the toll are the same charge.

The room rule of row 92d agrees on each table tried. On the point,
one ticket on a closing move needs outside room 1, 1, 2, 3, … and two
tickets need room 1. On the strip game the free moves are one to one
and a paid lift sends exactly two boards to one
([strip_law.py](strip_law.py), 2, 3 and 4 slots).

## What is not worked out

- The table's price here is 0 or 1. A move that sends many states to
  one loses more than one bit. The count of bits and its link to the
  ticket counts of row 92d are not stated in Coq.
- For the strip, tree and register games the card's price equals the
  table's price on every board counted, and the two programs in
  [Kept.lean](../uncomputation/algebraic/Kept.lean) prove it. A proof
  for the three games at every size is not written.
- In endless room a rise may cost a new place and no merge. One
  definition that charges for either is not written. The two-way
  string of row P18i, where every state also has a predecessor, is not
  treated.
- Pricing a merge is Landauer's measure of a logically irreversible
  step. The results here make the definition agree with what Chapter 0
  proves. They do not claim the measure is new.
- Neither edition prints any of this, and the definition in the book
  is unchanged.
