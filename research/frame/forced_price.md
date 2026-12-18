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
| `the_tickets_a_press_needs` | Hand out a numbered ticket at each press so that the new state and the ticket tell which state the press began in. That can be done with k tickets exactly when the move sends at most k states to any one state. |
| `free_exactly_when_one_ticket_covers` | The table's price is 0 exactly when one ticket covers the press. |
| `a_closing_needs_two_tickets` | Each closing move of the point needs two tickets, which is one bit. |
| `keeping_and_wiping_at_once_takes_two_bits` | A Thiele machine with one move that keeps the answer and wipes a scratch bit. The toll asks for 1. The table asks for four tickets, which is two bits. |
| `a_machine_that_stops_is_a_thiele_machine` | Take any finite states and moves and any test for "stopped" that stays yes once it is yes. If a permitted start is not stopped and some run from it stops, the machine is a Thiele machine at its table's price. Nothing is written on its card. |
| `stopping_sends_two_states_to_one` | Such a machine has a move that sends two different states to one. |
| `a_fresh_start_sends_the_whole_room_to_one` | A move that puts the machine in its start state whatever state it was in sends every state of the room to one. |
| `a_fresh_start_needs_a_ticket_for_every_state` | Such a move is covered by k tickets exactly when k is at least the number of states in the room. |
| `a_rise_with_no_merge_takes_a_new_place` | With no bound on room: if a move raises the reading and merges nothing, no two presses of it land on the same state. |
| `the_clock_takes_a_new_place_every_tick` | A counter is the example. Its reading rises at every tick, it merges nothing, and it never reuses a number. |

The test in `a_machine_that_stops_is_a_thiele_machine` may be any
yes-or-no test that stays yes. Read it as "has been set up" and the
same theorem says that setting a computation up is a rise that is paid
for like stopping one.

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

- The ticket count is proved here for one press. Row 92d is about
  every string of presses, and its proof is in Lean
  ([OutsideRoom.lean](OutsideRoom.lean)). The two are not joined in one
  formal statement.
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
