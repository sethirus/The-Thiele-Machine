# The card and the table in the register game

[MixPrice.v](MixPrice.v) compares the price on each card of the register
game of [RootMix.v](RootMix.v) with the price its table forces. Here they
agree with no exception: a move sends two different states to one exactly
when its card says 1. Three results replay closed under the global
context, with no assumption at all ([check_mix_price.py](check_mix_price.py)).

The register game is simpler than the pebble game on this point. Its free
moves (First, Next and Add) each add a fixed value into one register, and
pressing the same move again takes it back out, so they are one to one on
every state, not only on good boards. Its two priced moves always merge
something: Erase sends a register holding 1 and the same register holding
0 to one state, and Keep sends a board with the record open and the same
board with the record shut to one state.

| Result | What it says |
|---|---|
| `the_mix_card_is_its_table` | Over all states, a move sends two different states to one exactly when its card says 1. |
| `erase_merges_exactly_inside` | Among boards with n registers, Erase of register i merges two states exactly when i < n. |
| `keep_merges_with_a_register` | Among boards with n registers, Keep merges two states exactly when n is at least 1. |

So, as on the strip and the tree, the card still says 1 on a move that can
never act on the boards in play: Erase of a register that is not there, and
Keep with no registers at all. On every move that can act, the card is the
table.

[test_mix_price.py](../../tests/test_mix_price.py) checks the same
statements without Coq by listing every board of zero, one and two
registers holding values 0 to 7, for targets 1 and 2, and rejects three
changed sources.

## What this does not show

- The size of the register wall and the arrival times (89, 97 and 105
  instructions) are still the game's own theorems; this file is about where
  the price falls, not how large a total is.
- Both editions print this: ledger row T36d and the spec's Proposition `spec:card-is-table`.
