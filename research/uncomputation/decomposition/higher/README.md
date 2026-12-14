# How small a tree could expose a cheaper return?

RETURN-69 stays open. Here is a necessary test on a smaller board. It only
goes one way. The smaller board can grant a player a move that the large
tree would refuse.

Suppose a tree of height H between 69 and 133 can be reached and emptied
for H − 2 marks using H + 2 pennies. Reaching needs H − 3 and the return
needs one. At a fork write h for the child height, R for the side that
last starts from empty before the parent goes down, L for its sibling.
Cover L and replace the parent with a strip square as in the proof for
heights 44 through 66. Make the following changes to that proof.

1. At a crowded moment when R has h + 2 pennies, L has one. If that
   penny is away from its root, then L needs at least h − 6 further
   marks to reach its root. Indeed, the last grandchild started from
   empty must reach height h − 1 with h + 1 pennies. For h at least
   eight this costs two marks or more. Whenever L costs only one mark
   it must therefore have held just its root at that moment. The rest
   of its history is free. This argument works at the first such moment.
   It needs no upper bound on how much R spent. See TallCut.tall_cut.
2. At the very top R costs at least h − 3, since h is at least 68.
   Thus L costs exactly one on the way up. By the lone-root argument
   L consumes the single mark on the return. Covering L gives a tree
   with h + 2 slots on the way up and h + 3 on its free return.
3. At each subsequent fork the parent has h + 3 slots on the way up
   and h − 2 marks. At the first parent placement at most two marks
   remain. Both sides must stay occupied until the photograph. The
   first side to empty would have had to pay at least one by the
   reverse-play argument. Even one mark left cannot restore the two
   child roots. Project all moves from the empty side onward onto the
   two sides, ignoring the parent and strip. They share h + 3 slots
   on the outward trip. At the photograph there is a penny on the
   strip. Until the last penny above the children comes off, at
   most h + 3 slots are available to them even on the enlarged
   return. To lift that last penny both child roots must be recovered.
   The last side started from empty must reach its root in h + 2
   slots, costing at least h − 5 marks. See TallGuard.tall_protected.
4. Covering L saves exactly one mark. Saving two would leave h − 4
   to reach total height H on a tree of height h with a strip on top.
   If h is at most 35, truncate at total height 67 and apply the
   second price jump's strip exclusion. If h is at least 36 the
   first root already costs at least h − 4. The rest must be free.
   Cut down to 35 by the first jump argument, then apply the same
   exclusion. See TallLimit.tall_price.
5. Thus L has its free history from a lone root. It cannot empty before
   R on the return. If R empties with something higher still occupied,
   there is no free route to remove the last higher penny. Stop when R
   empties and pass the observed board and both legs down another level.
   See TallTrip.tall_trip.

High.height_eight concludes that the following trip would have to exist.
Reach position H − 8 on a strip fed by a height-eight tree, starting empty
with ten pennies and at most five marks. From that same board empty
everything for free with eleven pennies. A paid strip lift can drop a
penny without needing its predecessor. Free moves always need support.
The next test must cover strip lengths 61 through 125. The clean-up
condition must be preserved when shortening a strip. Truncating the
outward trip alone does not preserve it.

The reduction stops at eight because h − 6 falls to one at seven.
A proof that no such trip exists would give the missing lower bound.
A successful trip on the easier board still needs lifting to the original
tree before it can give an upper bound there.

## Recheck

Run `python3 research/uncomputation/decomposition/check_tree.py` from the
repository root. The final five modules test this reduction. No entry for
RETURN-69 can be closed from this necessary condition.
