# The card and the table on any graph

[StripPrice.v](StripPrice.v) showed that on the strip the price written on
each move's card is the price its table forces, except on moves that never
do anything. [GraphPrice.v](GraphPrice.v) proves the same for the pebble
game on every graph in which no node is its own predecessor, for any room
and any target. The tree of every height is such a graph
([RootTree.v](RootTree.v), `tree_loop_free`), so the result holds there
too. Five results replay closed under the global context, with no
assumption at all ([check_graph_price.py](check_graph_price.py)).

The states compared are the good ones of [RootGraph.v](RootGraph.v): the
pebbled nodes in rising order, no source pebbled, at most the room. Every
board met in a play from the empty board is good.

| Result | What it says |
|---|---|
| `the_card_price_is_the_table_price` | A move with 0 on its card sends no two good states to one. A move with 1 on its card that changes some good state sends two different good states to one. |
| `the_table_prices_exactly_the_priced_moves_that_act` | A move sends two different good states to one exactly when its card says 1 and it changes some good state. |
| `a_paid_lift_acts_exactly` | A paid lift of a node changes some good state exactly when there is a slot, the node is not a source, and some predecessor of it is not a source. |
| `commit_acts_exactly` | Commit changes some good state exactly when there is a slot and the target is not a source. |
| `the_tree_card_is_its_table` | The first result for the tree of every height. |

So the card and the table agree on every move that does anything. The
card still says 1 on a paid lift or a Commit that can never act: a lift
of a source, a lift of a node whose predecessors are all sources, and any
priced move when there is no slot.

[test_graph_price.py](../../tests/test_graph_price.py) checks the same
statements without Coq, by listing every good state of a chain, a tree of
height 2, a diamond and a node with two sources, for room 0 to 3 and
every target.

## What this does not show

- The register game of [RootMix.v](RootMix.v) is compared in
  [mix_price.md](mix_price.md), by a different argument.
- The sizes of the tree's prices are still the game's own theorems; this
  file is about where the price falls, not how large a total is.
- Both editions print this: ledger row T36d and the spec's Proposition `spec:card-is-table`.
