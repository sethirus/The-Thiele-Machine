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
| `a_question_keeps_its_answer` | Ask of a reading "is it at least a?". If the reading stays, that answer stays. |
| `a_rise_is_a_question_answered` | Every move that raises the reading turns one such answer from no to yes. |
| `a_machine_settles_exactly_when_a_question_does` | Some run raises the reading exactly when some run turns one such answer from no to yes. |
| `a_thiele_machine_is_a_machine_that_holds_a_point` | A finite machine whose reading stays is a Thiele machine at its table's price exactly when one of its yes-or-no questions is one. |
| `halting_sends_two_states_to_one_in_any_room` | With no bound on the states: if halted states stay where they are and a run goes from not halted to halted, the halting move sends two different states to one. The premise is the stay-put convention of ledger rows 5, P14 and P15, and the result is the one those rows already state. It does not apply to a machine whose halted state has no next step, or to one that keeps counting after it halts. Such a machine in endless room can halt with no merge. |
| `a_rise_with_no_merge_takes_a_new_place` | With no bound on room: if a move raises the reading and merges nothing, no two presses of it land on the same state. |
| `the_clock_takes_a_new_place_every_tick` | A counter is the example. Its reading rises at every tick, it merges nothing, and it never reuses a number. |

The test in `a_machine_that_stops_is_a_thiele_machine` may be any
yes-or-no test that stays yes. Read it as "has been set up" and the
same theorem says that setting a computation up is a rise that is paid
for like stopping one.

A yes-or-no question that is answered once and stays answered is the
point of Chapter 0. The kernel already proves that on a reading with
no two equal levels the questions together fix the reading
(`bp_thresholds_determine`), and that any machine that ever leaves a
state is the visible part of a Thiele machine whose record cannot be
worked out from what is visible (`moving_machine_is_a_shadow`,
`shadow_hides_history`).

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
([strip_law.py](strip_law.py), 2, 3 and 4 slots). The last section
proves this on good boards for any number of slots.

## What is not worked out

- The ticket count is proved here for one press. Row 92d is about
  every string of presses, and its proof is in Lean
  ([OutsideRoom.lean](OutsideRoom.lean)). The two are not joined in one
  formal statement.
- For the strip game the comparison of the card with the table is
  proved at every size ([StripPrice.v](StripPrice.v), see the section
  below). For the tree and register games the card's price equals the
  table's price on every board counted, and the two programs in
  [Kept.lean](../uncomputation/algebraic/Kept.lean) prove it. At every
  size it is proved for any dependency graph with no place feeding
  itself ([GraphPrice.v](GraphPrice.v)) and for the registers
  ([MixPrice.v](MixPrice.v)); ledger row T36d.
- In endless room a rise may cost a new place and no merge. One
  definition that charges for either is not written. The two-way
  string of row P18i, where every state also has a predecessor, is not
  treated.
- Pricing a merge is Landauer's measure of a logically irreversible
  step. The results here make the definition agree with what Chapter 0
  proves. They do not claim the measure is new.
- Both editions print this (book ledger rows P28b, P28c and P28d; the
  spec's `spec:tickets`, `spec:table-price`, `spec:definition-follows`
  and `spec:holds-a-point`). The definition in the book is unchanged:
  the results sit beside it as theorems about it.

## The strip game at every size

[StripPrice.v](StripPrice.v) compares the price written on each move of
the strip game with the price its table forces, for any number of slots
and any answer square. The boards compared are the good ones: squares
listed in strictly rising order, every square at least 1, and no more
pennies than slots. Every board met in a play from the empty board is
good. Eleven results replay closed under the global context
([check_strip_price.py](check_strip_price.py)).

| Result | What it says |
|---|---|
| `a_free_move_merges_no_good_boards` | Placing a penny and lifting one whose left neighbour is held are one to one on good boards. |
| `off_the_good_boards_a_free_move_merges` | The condition is needed. The list `[1; 1]` names a square twice, and the free move on square 1 sends it and `[1]` to the same board. |
| `good_boards_stay_good` | No move leaves the good boards. |
| `a_paid_lift_merges` | With at least one slot and a square from 2 up, a paid lift sends two different good boards to one. |
| `a_paid_lift_merges_only_pairs` | Two good boards that a paid lift sends to one are the same board, or one is the other with the lifted penny taken off. |
| `a_paid_lift_sends_no_three_to_one` | Of three good boards that a paid lift sends to one, two are the same. |
| `the_card_price_is_the_table_price` | On the machine `strip`: a move with 0 on its card is one to one on good states, and a move with 1 on its card that changes some good state sends two different good states to one. |
| `the_table_prices_exactly_the_priced_moves_that_act` | A move sends two different good states to one exactly when its card says 1 and it changes some good state. |
| `a_lift_acts_from_square_two` | A paid lift changes some good state exactly when there is a slot and the square is 2 or more. |
| `commit_acts_when_the_answer_fits` | Commit changes some good state exactly when there is a slot and the answer square is 1 or more. |
| `the_card_charges_an_idle_lift` | A paid lift of square 0 or 1 has 1 on its card and changes no state. |

So the card and the table agree on every move that does anything. They
differ only on moves that do nothing. The card still says 1 on a paid
lift of square 0 or 1, on every paid lift and on Commit when there are
no slots, and on Commit when the answer square is 0. The table says 0
on each of these.

Three limits. The pair of boards a paid lift merges is shown among the
good boards. It is not proved that both boards are met in a play from
the empty board. A count in
[test_strip_price.py](../../tests/test_strip_price.py) finds that with
one slot a play meets only `[]` and `[1]` and no paid lift changes
either, and that with 2, 3 or 4 slots every paid lift from square 2 up
changes some board a play meets. The table's price is stated here
directly as "sends two different good states to one". It is not joined
to `forced_cost` of Forced.v, which is defined for a machine with a
finite list of states, and the strip has no bound on its squares. The
tree and register games are not treated.
