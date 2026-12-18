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

## What is still missing

For the strip's rule the registers are a proved counterexample: a member
that drops the rule and beats the bound. No such machine is given yet
for the tree's rule or the registers' rule. Until each rule has one, the
table shows where each size is proved and not that each rule is needed.
