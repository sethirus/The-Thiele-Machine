# Pennies thirteen through seventeen at height six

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

[Thirteen.four_little_trees](checked/Thirteen.v) checks a 557-move
route with fifteen pennies. Pay 128 moves to leave the four roots
7 through 10, then use the eleven free places for a 136-move turn
on the right. Three free places let the left put down 3, 4 and 1,
then release 4 and 3. Place 2, then 0 on move 271. Undo 2 and use
29 and 30 to place 14, lift 6 and lift 14. The left can now undo
its five moves. The right clears in 141 moves, and the four little
trees go home in 136. The last four walks would have produced
the same roots from empty under a budget of fourteen.

The lower calculations match all three walks. **The finite lower
tables for all three supplies await Coq certification.** The savings from the twelfth through fourteenth
pennies are 60, 56 and 56 by this calculation. The fifteenth saves 54. This resolves three
local comparisons computationally. It leaves the general question open.

[Thirteen.sixteen_places](checked/Thirteen.v) checks 511 moves with
sixteen pennies. Fill the second little tree as well as the first.
The four left turns cost 122 going out and 128 coming home. The long
right turns cost 121 and 124. Place the root on move 250. With the
earlier minimum of 557, **any floor above 503** for the new clock
already implies that the sixteenth saving is strictly less than 54.
In particular the eight-peak calculation suffices for this comparison.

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
/tmp/slot_bound 6 15 8 --audit
/tmp/slot_bound 6 15 8 --audit-refined
/tmp/slot_bound 6 15 9 --audit
python3 research/uncomputation/tree_clock_tools/check_sixteen.py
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
|15|7|671, 617, 575, 559, 551, 553, 555|551|
|15|8|671, 617, 575, 559, 555, 555, 555|555|
|15|9|671, 617, 575, 559, 557, 557, 557|557|
|16|8|665, 607, 553, 511, 507, 507, 509|507|
|16|9|665, 607, 553, 511, 509, 509, 509|509|
|16|9 (refined)|665, 607, 553, 511, 509, 509, 509|509|
|16|10 (further splits)|665, 607, 553, 513, 511, 511, 511|511|

The sixteen-place replay runs the large cases one at a time. Allow
several minutes per case and at least 16 GiB of free memory. At
width eight, use the same three extra distances at heights four and
five as the fifteen-place width-eight test. Keep the cards fixed for
the move to nine entries. The two searches store 140,390,090 and
149,928,289 offers. The third run uses `6 16 9 --audit-refined`.
At three down the extra distances allow 15 dropping to 11 and 16
to 13. At two down they allow 16 dropping to 12 and 15 to 11.
This splits the same positions into 848,352 cards with 10,716,712
exits and 174,920,609 surviving offers. These finite lower calculations also await
kernel certification.

**Closing the two-move gap.** Run `/tmp/slot_bound 6 16 10 --audit-ten`.
Keep the earlier grouping through height four. At height five add the
36 distance columns printed in [the book](../../../monograph/sharing.tex).
For each of the first 31 triples (a,b,c), seed all boards of load at most
c with their distances at stock a. Continue at stock b. Five further
columns use one of those new distances as the seed price for another drop.
The seed depends on the entire earlier trip. Charging only the final leg
would let a pause hide a costly prefix. These columns just separate ties.
They do not restrict which walks can be used.

The 80,353,148 positions give 1,384,964 cards, 17,035,488 directed exits
and 211,682,468 surviving offers. The ten-entry check compares the first
eight bytes together and the two remaining bytes individually. The audit
packs all ten into six-bit fields with bit 32 reserved in each field.
The largest entry is 16. Both directions give 511 as the smallest bound.
The numbered play attains it, so the saving from the sixteenth penny is
46 by these finite calculations. The lower search remains outside Coq.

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

With fifteen pennies the eighth entry removes a false bargain.
The seven-entry floor of 551 cannot be attained. The eight-entry
pass uses 342,521 cards and 93,750,248 surviving offers.
Odd length leaves 555 and 557. In particular 611 minus the new
time cannot exceed 56.

At width nine and supply fifteen add four height-five tie breakers.
With at most three down allow 14 dropping to 10 or 15 to 12.
With at most two down allow 15 dropping to 11 or 14 to 10.
On the resulting 628,388 cards and 7,371,356 exits, width eight
alone gives 110,495,270 offers and prices 671, 617, 575, 559, 555,
557, 557. The `--audit-refined` command above holds this grouping fixed
for the eight-entry control.
The nine-entry calculation has 117,576,822 offers. It rules out
the last apparent 555, at a five-nine split. On the return trip
a peak of six on one side and level nine on the other already
exceed fourteen. Eight entries can miss that conflict.

For load n the other load is at most stock minus one minus n.
In the price table the largest relevant opposite index is the
smaller of this and the width. Call it b. Clip a peak by subtracting
supply minus b and compare against b. This preserves every conflict
with an index at most b. The two directions use different supplies.
The queue still retains all nine entries when present.

The queue retains all earlier prices for the final comparison.
When deciding whether to add an offer at the next time, it suffices
to look at the lowest peak lists seen so far. If a later offer has
lower peaks it can reject any future arrival the earlier offer could
reject, since all arrivals are processed in time order. Offers tied
at one time are reduced before they are extended. An edge changes
the load by one, so its two ends have opposite time parity.
At a fixed load only the occupied coordinates through the chosen
width are needed. Each live peak is at least the load. This lets us
allocate a separate price table for each load and discard the larger
side's table after matching it against every possible smaller load.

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
3. Through seven peaks, reprice each occupied card separately, taking explicit minima over
   all its offers in either direction. Compare words by testing every
   pair of positive indices on the two branches for simultaneous
   overflow. Minimize first over compatible outward words, then over
   compatible return words. For each smaller final load compare the
   result with the fast calculation, which instead uses greatest
   partners and a table of prefix minima. Both computations include
   the final root placement and reserve its penny on the way home.

4. At eight or nine peaks the direct table of every pair of active words is
   expensive. Repeat the minimization in reverse, looking up each
   larger-load price against minima on the smaller side. For each
   partner coordinate start at the maximum and decrease it until
   every simultaneous overflow is excluded. This reuses the per-card
   prices and prefix-minimum routine. Compare all load minima.

The second pass shares the generated data and compiler with the first.
It checks these finite inequalities directly. [Rounding](checked/Rounding.v) proves why the load-dependent conflict tests are exact and the local rounded
comparisons suffice, including the transition to
[Crossing.last_root](checked/Crossing.v). Recheck it with
`python3 research/uncomputation/tree_clock_tools/checked/check_ranks.py`.
The proof assumes valid cards and coverage and a checked final price.
The kernel checks the walks and the rule for the lower test. Porting the new
finite lower table to the kernel remains part of TREE-SLOT.

## Finding the route again

With sixteen pennies the four roots leave twelve places. The index
has 116,125,770 positions. Use twelve places and then eleven from
pauses with at most nine down. For the trip home search from empty
with eleven places and then ten from pauses with at most eight down.
Match the same ten-penny endpoint on both trips.
[Changing the handoff](four_roots.md) tests all 27 endpoint loads
for this construction with the optional `16 --compare` argument. The prices are
121 + 1 and 4 + 124.

For the fifteen-penny walk the search on the right needs just eleven
places. Index 39,264,806 possible boards. From empty, search with
eleven places, then continue from all pauses with at most eight down
using ten. Do the same with ten, then nine from pauses with at most
seven down. Select an identical nine-penny finish with the branch
root occupied that minimizes the sum. This costs 136 + 1 moves
going out and 4 + 141 coming back. The left walks use the elementary
leaf rule printed in the book. The program checks every final toggle
on all 127 numbered places before reporting success. It writes nine
turns for this supply and needs less than one GiB here.


For thirteen and fourteen places the route finder uses more memory than replaying the printed moves.
Allow about 10 GiB at thirteen places and 18 GiB at fourteen. It prints eleven lines in heap numbering with
the length and progress reports on standard error.

```sh
g++ -O3 -std=c++17 research/uncomputation/tree_clock_tools/slot_walk.cpp -o /tmp/slot_walk
/tmp/slot_walk 13
/tmp/slot_walk 14
/tmp/slot_walk 15
/tmp/slot_walk 16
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

## Two more places

Take the first 121 moves on the right of the sixteen-place walk.
With one more place we can keep leaf 97 between moves 11 and 46.
Delete both moves. With two more places also keep 96 between moves
15 and 79, using the original numbering. Both changes save a lift and
a replacement. The right branch now takes 119 or 117 moves to leave the
same nine pennies in place.

Build the four little trees on the left with all the available places,
then make the right moves just described. With seventeen places, play
3, 4, 1, 4, 2. With eighteen, play 3, 4, 1, 2 instead. Place 0.
Reverse the trip with one fewer place available, keeping the same short
list at the turn. This gives

* 17 places, (118 + 119 + 5) + 1 + (122 + 121 + 5) = 491 moves.
* 18 places, (116 + 117 + 4) + 1 + (118 + 119 + 4) = 479 moves.

[NextTwo.v](checked/NextTwo.v) checks both plays at the numbered sites.
Neither witness alone determines the optimum. Yet the clean floor
4·127 − 1 − 2S gives at least 473 moves in 17 places and 471 in 18.
Thus the saving from place 17 is at most 511 − 473 = 38, below 46.
It is also at least 511 − 491 = 20. The saving from place 18 is at
most 491 − 471 = 20. These settle (CV) at 15 and 16 given the finite
optima at 15 and 16. At 17 we can use the visit threshold instead.

## Lending a leaf for two moves

The 479 can be improved. Read the [eighteen-place visit](reach_h6_s18.txt)
up to the placement on top, leaving that last move out. At just three
instants all eighteen places are in use. Make a second copy in which
we lift a leaf before each of those moves and replace it just after the
following move. Here are the original move numbers and the sites, with
the top numbered zero.

| Peak | Leaf lent | Place it back after |
|---:|---:|---:|
| 200 | 93 | 201 |
| 214 | 82 | 215 |
| 230 | 85 | 231 |

The second copy needs just seventeen places and ends on the same board.
Do the original 235 moves, place 0, and undo the second copy. The total
is 235 + 1 + 241 = 477. [Peaks18](checked/Peaks18.v) checks every move.
This play alone would need a lower bound of 485 at seventeen places
for the comparison. The eight-peak search gives just 479. We can do
better by changing the order of the placements.

## One peak is enough

[NoSlack.v](checked/NoSlack.v) uses the height-six row of Printed.paper.
For any positive height, let N denote the number of sites and take
1 ≤ S ≤ N. Suppose the visit floor 2N−S is unattainable. Then every
visit needs at least 2N+2−S moves. Indeed, even one visit with no
repeated placement would suffice by Fill.reach_exact. Otherwise at
least N+1 placements are required. The Coq proof uses the equivalent
parity count on each site's toggles.

Take a clean walk and split at the **last** placement of the root.
The first part, including this move, is a visit. Undo the second part,
omitting the permanent root, and place the root. This too is a legal
visit, since no site needs the root, the two children are present at
the turn and there is a free place. The two lengths sum to the clean
length plus one. Thus the clean floor has a gap of at least four.
The argument also covers walks that toggled the root earlier.

At seventeen places we get at least 477. At eighteen the clean floor
471 is unattainable by the threshold 19. The length has to be odd,
so at least 473. To attain 473, pair the retained branch schedules
from thrplay.py at height five and cap eighteen. Among merged lists
ending with at most seventeen sites and peak at most eighteen, minimize
twice the length plus twice the number of visits to load eighteen.
This is a way to find a witness, with no optimality premise about the
pruning. The [independent replay](../../../tests/test_one_peak.py)
reads the actual list of 235 moves from NoSlack.v. Its only peak is
move 208. On the inside copy, lend leaf 109 across moves 208 and 209,
which place 26 and lift 53. Both copies end on the same board. We get
235 + 1 + 237 = 473. With the nineteenth place the floor 469 is
attained. Hence 477 + 469 = 2 · 473 proves (CV) at 17.

## The clock at seventeen

[Loan17.five_loans](checked/Loan17.v) reduces 491 to 483. The list of
236 moves would need eighteen places. At the only peak of eighteen,
lend leaf 118. The outside walk now fits in seventeen places. For
the second walk lend 102, 118, 117 and 126 at the intervals in
[the replay](../../../tests/test_one_peak.py), which counts positions
in the original list. The two middle loans overlap. The copy now fits
in sixteen places, and both copies leave the very same sixteen sites
occupied. So 238 + 1 + 244 moves suffice.

From the repository root the command below rebuilds all three relaxations
and checks their complete outputs, including the audit in both directions.

```sh
python research/uncomputation/tree_clock_tools/check_seventeen.py
```

All start with 106,952,355 height-five cells. Eight peaks give
508,343 cards, 6,674,838 exits and 191,935,069 offers. Nine peaks and
the extra four distance columns give 1,037,421 cards, 13,981,722 exits
and 249,093,264 offers. The first two give the same row for smaller final loads
one through eight, respectively 659, 597, 541, 491, 479, 479, 479, 479.
This is a finite lower search outside Coq. The interval left by these
two runs is 479 through 483 in steps of two. The comparison at stock
17 proved above uses only the weaker 477 bound from the visit threshold.

The third search keeps the nine peaks and asks for 67 further distances.
Run the compiled search with `6 17 9 --audit-chained`. Allow roughly
25 GiB for this larger table. Each extra column starts from a previously
computed column. For example, start with the distance using fifteen
places. At load at most two, let the available stock fall to twelve.
From that new column permit a drop to eleven at load at most four,
then to ten at load at most five. The starting prices for each stage
are the preceding distances at every qualifying board, without
rounding. The first ordinary distance is stored one above zero, so
zero can continue to mean unreachable.

I chose those comparisons by following changes of stock on cheap
profiles of the previous relaxation. This choice affects the ability
to tell two boards apart. It places no condition on any walk. The
complete graph is built again with the longer keys. Every edge still
projects to an edge or stays in the same class. The extra columns
cannot exclude a play on the grounds that it followed some other
pattern of allowances.

This gives 2,129,295 cards, 27,431,962 directed exits and 298,380,660
offers. The smaller final loads one through eight cost at least
659, 597, 541, 491, 483, 483, 483 and 483. Thus the finite calculation
meets the 483-move play. The savings at stocks 16 through 19 in
succession are 46, 28, 10 and 4 moves. The new lower comparison
depends on the numerical search. Coq checks the attaining play and
the comparison at 17 that uses only the weaker lower bound above.
