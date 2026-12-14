# Why the return price changes at height 69

For each complete binary tree of height H from 69 through 133, allow H + 2
pennies and no deadline. Count paid lifts, take a copy of the answer and
clear the same board. [TallReturn.tall_return](TallReturn.v) gives a play
with H − 3 marks out and two home. Every split costs at least H − 1 in
total. This does not say every optimum has the same split.

At 68 the cheapest visit costs 65 and the round trip 66. At 69 the visit
costs 66 and the trip 68. The extra cost appears when we ask for the
borrowed room back. The height-six construction uses free cleans of
smaller trees, so it still works at 133 where the whole tree's free
room requirement changes.

## Following the same photograph down to height five

1. Use the [earlier cuts](../../decomposition.md#why-this-covers-every-play-at-heights-44-through-66).
   At each fork write j for the height of a child. The fork has j + 3
   pennies on the way up. The parent becomes the first square of a
   strip. The outward price on a height-j tree with j + 2 pennies and
   a strip continuing to H is at least j − 3 for j ≥ 6
   ([TallLimit.tall_price](TallLimit.v)). Thus a suffix of a cheapest
   visit is itself cheapest even among visits ending on different boards.
2. [TallCut.tall_cut](TallCut.v) saves a mark for j ≥ 6. If the cut
   saves just one, the hidden branch has a free history from a lone root.
   The old proof with j − 3 marks still applies until the first parent
   placement costs j − 2. In this extra case take a moment when the
   last-started side uses j + 2 slots. Its sibling has one penny.
   A misplaced penny forces at least j − 6 further marks in that sibling
   since one of its children starts empty. This suffices from eight up.
   At six and seven, if the cut saves less than two, reconstruct the
   misplaced penny for at most one mark by a clean play on its own
   subtree and follow that sibling instead. It has spent at most one
   more since that position. Two marks suffice, saving at least two.
3. At the top the chosen side needs at least j − 3 marks. Exactly one
   is saved, and the hidden side consumes the one return mark. At
   subsequent forks the first parent placement leaves at most two marks.
   Emptying the first side costs one by reversal. The following argument
   applies to any such emptying, down to j = 5.
4. [Restart.stays_lit](Restart.v) forbids a bare parent and strip from
   then to the photograph. Otherwise omit upstairs moves to that bare
   position, then look at the next parent placement. The last child
   started from empty uses the entire remaining mark to reach its root.
   The free continuation would give a one-mark climb to H after projection,
   contradicting the first jump. With a penny upstairs only j + 2 slots
   remain below. Regaining both child roots requires at least j + 3.
5. [Thrift](Thrift.v) and [NoWaste.keep_both](NoWaste.v) delete the moves
   made in a side from any time it is empty in this stretch. A free
   change of the parent would be the only move outside that side that
   could require it. Hence no further mark can be spent there on the way
   up, or the deletion would give a cheaper visit. On the real return,
   before the last upstairs penny can come off, both roots must reappear.
   At most j + 3 slots are available below until then. The last child
   started from empty must reach its root in j + 2 slots for free,
   an impossibility.
6. [TallGuard](TallGuard.v), [TallTrip](TallTrip.v) and [High.height_five](High.v)
   keep the outward board and free return together. At j = 5 the
   smaller game gets all three marks on the way up and need only empty
   the strip on the way home. It has seven slots out, eight home and
   between 64 and 128 squares above the tree.

## The last mark

Reaching square 64 alone is too weak a test. Use the same fold as for
the [earlier obstruction](../stem/Unfold.v). Count only marks still paid
after folding. Through two marks even square 47 is excluded.

* [free_strip.py](free_strip.py) proposes a diagram for a six-penny
  strip. [Shared](../stem/Shared.v) and [SixLaw](SixLaw.v) check free
  moves on all 64 squares and exclusion of 64. They need closure of
  the set and exclusion of the goal. Minimality of the set is unnecessary.
* [Carry](Carry.v), [Rule](Rule.v), [ThirdCheck](ThirdCheck.v) and
  [BridgeSix](BridgeSix.v) check every board in the old three price
  classes under no change or one deletion. The strip is on that
  six-penny list or the foot is on the zero-mark list. The unchanged
  case includes deletions outside the visible bits.
* [SixForward](SixForward.v), [Ending](Ending.v) and [LastPayment.at64](LastPayment.v)
  carry the disjunction through every remaining free move. A foot off the
  zero-mark list occupies at least one slot. A foot on it stays on it and
  cannot supply square 1 on the return while a strip penny remains.
  A visit to any square numbered 64 or higher therefore precludes
  clearing the strip. [TallReturn](TallReturn.v) lifts this obstruction
  back to the original game and matches the construction.

The proof in [both editions](../../../../monograph/tree_home.tex) uses
ordinary lists. The separate test constructs all 1,626,196 strip boards
by individual moves and checks the 1,194,200 starting rows directly.

## Recheck

From the project root run

```sh
python3 research/uncomputation/decomposition/check_tree.py
python3 -m pytest -q tests/test_tree_home.py::test_last_mark_on_the_strip
```

The first builds in an empty directory, checks the assumptions reports
and calls coqchk. The second uses no decision diagrams.
