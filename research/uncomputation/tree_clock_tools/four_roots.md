# Where a shorter walk would have to change

Here is a smaller question for sixteen pennies on the height-six tree.
Can we get home in 509 moves by keeping the four little trees but
changing the long turns on the right? The table below tests a precise
version of that question.

## What stays fixed

Read both trips towards the meeting board, one forwards from empty
and the other backwards from the final position. In the second trip
the root already holds one penny. In each direction finish the four
little trees on the left before starting anything on the right. Use
the printed 122 and 128 moves. On the left that leaves just 7, 8, 9
and 10. Then place 3, 4, 1 in that order, lifting neither, one or
both of 3 and 4 afterwards. Use the same left endpoint on both
trips. Only the left *count* matters to the right, so it makes no
difference which of 3 and 4 stays. Place 0 once, between the trips.

The right can make any legal moves, including moves between individual
steps of this last change on the left. Each trip must finish at the
same right board with 2 occupied.

## Why the enumeration suffices

At the moment 1 goes on, seven pennies are on the left. Move all
the earlier right steps on that trip to just before the placement
of 3. This preserves their order and leaves four down on the left
throughout, at most as many as before. Make the whole left change
at once. There is room since the right load at the instant 1 went
on was at most nine going out and eight coming home. Do all the
later right steps after this change. That only frees room too.
No instruction below the top uses a child across the two halves.
Thus the cheapest trip in this family has a representative of this
simpler form.

Let i be the final left count. Starting from empty on the right,
search with twelve pennies on the way out and eleven on the way
back. Keep each reachable pause with at most nine and eight down
respectively, at its shortest distance. From all those pauses
continue with 16−i and 15−i pennies respectively. When starting from
pauses at different distances, process the smallest distance first,
adding one on each step. This finds the shortest two-stage price for
every endpoint. Indeed the first missing improvement would have a
cheaper predecessor that the search already expanded, or would itself
be a starting pause.

The code stores boards up to exchanging children. An exchange maps
each move to a legal move of the same price. It fixes the empty board
and the branch root. Thus two trips reaching the same class can be
aligned by applying one such symmetry of the tree to the entire
second trip. The program minimizes the sum on a common endpoint,
before forgetting which endpoint it used. Adding minima independently
at the same count could give a false bargain.

Add 122 + 128, two changes of 10−i moves apiece, and one move at the
top. The right load at the meeting is at least one and at most 15−i.
That gives 10 + 9 + 8 = 27 pairs to test.

## All 27 comparisons

The first column gives the left count. The remaining entries are
total move counts, starting at one penny on the right. Each row
stops when all fifteen available places are filled.

```
5 763 673 633 597 571 549 533 519 515 511
6 761 671 631 595 569 547 531 517 515
7 759 669 629 593 567 545 529 515
```

The best price here is 511. The [printed route](../../../monograph/sharing.tex)
achieves it. A 509-move search must change more than the timing
of this handoff, the two long right walks or the choice of which
parents to leave in place.

## Repeating the calculation

Run from this directory with a C++17 compiler. The final two numbers
on each result line are the two right distances. The cost includes
both sides and the top. Search timings vary.

    g++ -O3 -std=c++17 slot_walk.cpp -o check
    ./check 16 --compare > turns.txt 2> actual.txt
    grep '^left ' actual.txt

This supplementary finite search has no kernel certificate. A play
starting on the right before the four small trees are finished, or
using a different left construction, can escape the family.
