# The thirteenth and fourteenth pennies at height six

With no marks, the job is to go from an empty 127-place binary tree
to the root alone. The earlier 685-move solution leaves two pennies on
the left and then lets the other side work. The new route hands the
space back and forth. It puts the root down at move 327, with five on
the left and seven on the right. Clearing those branches takes 340
more moves, with one place now occupied permanently.

The printed [eleven turns](../../../monograph/sharing.tex) and
[Thirteen.eleven_turns](checked/Thirteen.v) give an upper witness
without relying on the search. Try leaving 12 occupied on the first turn. With fourteen pennies,
the same 399 moves in the middle still work, since they never touch
that place. Replace the opening 132 moves with 103 and the last 136
with 109. [Thirteen.keep_twelve](checked/Thirteen.v) checks the
611 moves, including the top at 298.

The lower calculations match both walks. **Both lower tables await
Coq certification.** The savings from the twelfth through fourteenth
pennies are 60, 56 and 56 by this calculation. This resolves the two
local comparisons computationally. It leaves the general question open.

## Replay

From the project root with Coq, Python, pytest and a C++17 compiler
available, run the following.

```sh
python3 research/uncomputation/tree_clock_tools/checked/check.py
python3 -m pytest -q tests/test_tree_sharing.py tests/test_slot_bound.py
```

To see the individual prices, run the following. Allow several GiB of
memory for the largest table. The last argument turns on the second
pass. No precomputed table or answer is supplied to the executable.

```sh
g++ -std=c++17 -O3 research/uncomputation/tree_clock_tools/slot_bound.cpp -o /tmp/slot_bound
/tmp/slot_bound 6 11 4 --audit
/tmp/slot_bound 6 12 4 --audit
/tmp/slot_bound 6 13 5 --audit
/tmp/slot_bound 6 14 7 --audit
```

Arguments are height, supply and number of peak entries retained. An
unreachable pair in this relaxation rules out a real pair. A finite
price is only a lower bound until a legal play attains it. In
particular, retaining too few peaks can give a price nobody can pay.

| Supply | Peaks | Smaller branch loads in order from one | Minimum |
|---:|---:|---|---:|
|11|4|871, 787, 783, 787, 797|783|
|12|4|777, 727, 723, 723, 723|723|
|13|5|713, 671, 675, 667, 667, 667|667|
|14|7|679, 631, 617, 615, 611, 613|611|

The eleven-slot fifth entry is a bound for this particular grouping.
The existing [eleven-slot replay](checked/check_eleven.py) uses a
different grouping and gets 795 there. Both give 783 overall. At
thirteen, keeping six peaks gives 713, 671, 675, 667, 667, 671.
Changing the discount can change individual entries even when the
overall minimum stays the same.

At fourteen places a five-peak calculation gives only 589, and six
peaks give 607. Seven suffice. The half-tree has 33,699,169 positions
before grouping, 258,191 cards, 2,833,574 directed exits and 44,409,519
surviving offers. Round each present peak up to at least six and
subtract seven on the way out and six on the return, clipping at zero.
The lowest price has five pennies on one side and eight on the other.

## What the second pass checks

1. Revisit each represented position before discarding a child grid.
   Check the empty position, its descendants' loads and root bits,
   both ordered child moves and every allowed parent flip. Every
   destination within budget must have a card and a corresponding
   arrow. This proves coverage inductively from the two leaf cards.
   The split into cards can be arbitrarily generous.
2. At height five start with a zero-time empty offer. For each offer
   and every exit, recompute the next peak list. The destination must
   include an offer no slower and no higher in any coordinate. The
   update takes maxima and deletes a tail, so it preserves comparison.
   Induction on path length now covers all real paths, regardless of
   the order of the queue or which offers were pruned. With five
   entries at supply thirteen, rounding a live peak below seven up to
   seven changes neither clipped list. Absent entries stay zero.
3. Reprice each occupied card separately, taking explicit minima over
   all its offers in either direction. Compare words by testing every
   pair of positive indices on the two branches for simultaneous
   overflow. Minimize first over compatible outward words, then over
   compatible return words. For each smaller final load compare the
   result with the fast calculation, which instead uses greatest
   partners and a table of prefix minima. Both computations include
   the final root placement and reserve its penny on the way home.

The second pass shares the generated data and compiler with the first.
It checks these finite inequalities directly. The separate kernel
check covers the walk and the general sharing test. Porting the new
finite lower table to the kernel remains part of TREE-SLOT.

## Finding the route again

The route finder uses more memory than replaying the printed moves.
Allow about 10 GiB at thirteen places and 18 GiB at fourteen. It prints eleven lines in heap numbering with
the length and progress reports on standard error.

```sh
g++ -O3 -std=c++17 research/uncomputation/tree_clock_tools/slot_walk.cpp -o /tmp/slot_walk
/tmp/slot_walk 13
/tmp/slot_walk 14
```

The search fixes a pattern of pauses. The right branch can use all
thirteen places, then nine, then eight. Give the left eleven and
then eight. To see why this works, start with the right branch and
pause at up to two occupied places. Work on the left and pause at
up to four. Return to the right and pause at up to five. Finish
the left with five, then the right with seven. Repeat the search
from empty with one fewer place at each stage for the trip home.

With fourteen places the right branch gets fourteen, ten and nine
on the outward trip. Pause with at most three down, then at most six.
End with eight. The left keeps the old allowances. The branch index has
841,128,526 positions built from 1,234,999 smaller shapes.

Within each 63-place branch, enumerate boards up to child exchanges.
At thirteen places, the 873,744 possible smaller subtree shapes give 322,215,124 indexed
positions including unreachable ones. Each change of allowance seeds
the next search with every permitted pause at its actual arrival cost.
Select a common endpoint for the two directions on each side by minimizing
the sum. Recover paths by trying concrete toggles that reduce the recorded
distance by one. Reverse the outward lists, interleave the turns, and check
the resulting whole-tree moves directly. The pauses constrain this upper
search only. The lower calculation allows arbitrary interleavings.
