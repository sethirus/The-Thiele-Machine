# What the base proves and what each model adds

Does every bound in the book follow from the definition of a Thiele
machine? No. The definition says why keeping an answer has a bill. It
does not say how large any bill is. This note lists what rests on the
definition, what rests on each model's own rules, and the record that
keeps the two apart.

## The base

A Thiele machine has a reading that no step lowers, a price of at least
one on every instruction that can raise it, and a permitted start from
which some run raises it. [Root.v](Root.v) proves three things for any
such machine, with any reading and any instructions.

- A raised reading never returns to its start (`no_return`).
- A finite room closed under the instructions holds a priced move that
  raises the reading and sends two of the room's states to one
  (`raise_merges`, `toll_on_the_merge`).
- Without such merges, T turns of a raising word need more than T
  places (`room_for_turns`).

For a finite desk with fixed buttons, [row 92d](button_room.md) goes
further and gives the exact outside room press by press.

## What the base leaves open

The base does not fix a size. Three proved comparisons show it.

- **Two desks.** Both are Thiele machines with the same window, the same
  penny price and the same count of arrows into each place on each
  press (`desk_member` in [ButtonLaw.v](ButtonLaw.v)). Kept without
  loss for T presses, the first needs 1 + 2T outside settings and the
  second needs 2^(T+1) − 1. After ten presses that is 21 against 2,047.
- **Pennies and registers that mix.** Both games are members
  (`strip_member`, `mix_member`). With five slots, answer 29 takes the
  pennies 91 ticks and the registers 89 (ledger row T30b). The
  registers may hold the sum of two answers. A penny sits on one square.
  Nothing in the definition mentions either rule.
- **A line and a tree.** Both are members (`strip_member`, and
  `tree_member` for heights 1 to 133). The strip's wall and the tree's floors are different
  formulas, because the two dependency shapes are different.

## What reaches the base

[The record](rooted.json) is made by following the proof of each result
with Coq's `Print All Dependencies`. These nine results reach the
definition or the root theorem.

| Game | Result | Reaches |
|---|---|---|
| Strip | `strip_member` | the whole definition |
| Strip | `commit_merges_by_the_root` | `raise_merges` |
| Strip | `every_kept_reading_is_paid` | `no_return` |
| Tree | `tree_member` | the whole definition |
| Tree | `gcommit_merges_by_the_root` | `raise_merges` |
| Tree | `tree_kept_reading_is_paid` | `no_return` |
| Registers | `mix_member` | the whole definition |
| Registers | `keep_merges_by_the_root` | `raise_merges` |
| Registers | `mix_every_kept_reading_is_paid` | `no_return` |

In each game the reading is the kept answer and the priced move is the
one that keeps it. So the base supplies this much: the move that keeps
the answer sends two states to one, and a reading that stays was paid
for.

## Sizes

These six results are sizes. Each reaches its game's own counting
theorem and neither the definition nor the root.

| Game | Result | Rests on | The game's own rule |
|---|---|---|---|
| Strip | `reach_ceiling` | `reach_wall` | a penny moves only beside a penny |
| Strip | `strip_ceiling` | `reach_wall`, `settle_ceiling` | the same, and the last penny must be alone |
| Tree | `tree_reach_floor` | `LastPennyFloor` | a penny needs both children covered |
| Tree | `tree_settle_floor` | `LastPennyFloor` | the same |
| Registers | `mix_ceiling` | `whole_answers_are_inside_the_reach` | a step adds one register's contents into another |
| Registers | `keep_ceiling` | `whole_answers_are_inside_the_reach` | the same |

[The check](check_rooted.py) fails when a result changes side. A size
cannot be reported as following from the base.

## Models that are not built as machines

The alarm, the sealed box and the box with fresh supplies are not
Thiele machines in this repository. Each could be made to satisfy the
definition by taking cumulative risk, entropy or damage as the reading,
since none of them falls. That was tried and removed. Noise destroying a
memory is not a record that anyone keeps and relies on, and the price of
such a machine is the count of ticks under another name.

| Model | Where its bound is proved | Its own premises |
|---|---|---|
| Alarm | [Alarm.lean](Alarm.lean) | a check of a given price gives a false alarm with at least a chance that falls exponentially in the price |
| Sealed box | [Linked.lean](Linked.lean), [Lifetime.lean](Lifetime.lean) | every bit takes an independent sign flip with chance p at every tick; controls are unital |
| Box with supplies | [Refill.lean](Refill.lean) | the same noise; a control may remove entropy, and what it removes is counted as supply |

[The synthesis note](synthesis.md) says which parts these models share
with the games, with proofs, and where the connection stops. It does not
make these models instances of the definition, and no bound above is
claimed to follow from it.

## Drop a game's rule and its size goes

Each size rests on a rule of its game. The book already has, for each
rule, a proved result that drops the rule and passes the size.

| Rule dropped | The size it passes | The result |
|---|---|---|
| A penny holds one answer whole | Five pennies need 91 ticks for answer 29 | Five registers that may hold sums take 89 (ledger row T30b) |
| A place starts empty and holds one finished value | Pennies need h + 2 places to reach the root of a tree of height h, however many marks they spend (row T20); with h + 2 the bill grows with the height (`tree_reach_floor`) | Three bits that start holding anything give the root of a tree of any height and erase nothing (`restore` in [Calls.lean](../uncomputation/algebraic/Calls.lean)) |
| A register is used only when it holds whole answers or their sums | S registers that erase nothing reach no farther than answer 2^S − 1 (row T29, `mix_ceiling`) | Two bits that start holding anything follow a chain of one-bit tables of any length and erase nothing (`computes` and `uniform` in [BinaryChain.lean](../uncomputation/algebraic/chains/BinaryChain.lean)) |

The last two pay in time, and they change what the places are allowed
to hold. That is the point: the walls and floors are facts about pennies
and sums, and the definition of a Thiele machine says nothing about
either.

## The two programs as machines

[Kept.lean](../uncomputation/algebraic/Kept.lean) builds both programs as
Thiele machines the way the three games are built. A worker has a board
and moves on it. Beside the board sits a record, open or kept. The
record is the reading. Keep is the only priced move and the only one
that can raise the reading, and it raises it only when the board holds
the answer.

- `member`: any worker that can reach a board holding the answer is a
  member, and its run that keeps the answer has total price one.
- `keep_merges`: Keep sends the open state and the kept state to one.
- `tree`: the three-bit program is a member for a tree of any height,
  any tables and any starting contents. Every move on the three bits is
  one to one.
- `chain`: the two-bit program is a member for a chain of any length,
  any tables and any starting contents. Every move on the two bits is
  one to one.

So for each rule there is a member of the definition that drops the
rule and passes the size. [The check](../uncomputation/algebraic/check_kept.py)
compiles the definition, both programs and Kept.lean from source.
[The tests](../../tests/test_kept.py) go through every state and move of
the three-bit worker and reject five weakened sources.

One difference from the games remains and is part of the comparison. The
games' places start empty. These programs' places start holding
anything and are handed back as they were, which is a stronger promise,
and they take longer.

## The room rule fed the strip game

Row 92d is the one rule in the book that takes any finite desk's own
table and returns a size, the outside room. [strip_law.py](strip_law.py)
feeds it the strip game's table, the one in [RootStrip.v](RootStrip.v),
for 2, 3 and 4 slots. The test fixed before the run: the rule returns
the wall if some number it gives moves with the slots and the marks as
the wall does.

It does not.

| Slots | Wall for 0, 1, 2, 3 marks | Room after 0 to 12 presses, no loss allowed | Room with one bit per paid lift |
|---|---|---|---|
| 2 | 3, 4, 5, 6 | 1, 1, 1, 1, 2, 3, 4, 6, 9, 13, 19, 29, 45 | 1 |
| 3 | 7, 9, 11, 13 | the same | 1 |
| 4 | 15, 19, 23 | the same | 1 |

A search of every board finds the wall in each case. Every free move
is one to one on the boards, and a paid lift sends exactly two boards
to one. So the rule says what the base says: a paid lift loses one bit,
and one ticket pays for it. It is the same answer for every slot count,
from the empty board or from every board. How far the pennies get
comes from the strip's own rule, a penny goes down only beside its
left neighbour, and the room rule never reads that.

The other desk rules read the same table and do return exact answers,
to their own question. The marked-walk rule of row 92j finds no mark
among the free moves, so the free moves need no outside room however
long they run. With the paid lifts at one ticket it finds a marked
cycle, so keeping every button string without loss needs room that
keeps doubling. With two slots and three squares the exact base from
the pole rule is the real root of x³ − x² − 1, about 1.4656, and with
one more ticket on each paid lift the base is 1. These rules answer
what it costs to keep every play without loss. The wall answers how
far the best single play gets on a budget of marks. No rule in the book
answers that second question for an arbitrary table.

