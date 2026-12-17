# Exact marks at full speed for a clean root

On a complete height h tree with N sites, 2N−1 moves ending at the root
alone force N placements. Every site was needed, so each was placed
once. There is no restriction on interleaving the branches.

| Height | Places | Minimum marks | Moves |
|---:|---:|---:|---:|
| 7 | 14 | 33 | 509 |
| 7 | 15 | 31 | 509 |
| 8 | 15 | 65 | 1,021 |
| 8 | 16 | 60 | 1,021 |

Thus 31 marks buy the first speed at exactly 15 places and 64 buy the
second at exactly 16. Smaller stocks cannot help, since every schedule
fits unchanged in a larger stock. [Earlier.v](Earlier.v) verifies the
two successful budget witnesses directly on numbered boards.

## Passing from an arbitrary play to a list

Mark a vertex if its lift costs one. The root stays down. Descend from
the root and cut at the first marked vertex on each path, ignoring
paths with no mark. Each cut has positive height since lifting a leaf
is free. These subtrees are disjoint.

At the root placement, the entire tree above the cuts must be present,
including the cut roots. Indeed the children must be present. Each
unmarked child must be lifted later with both its own children
present. They had to be present at its placement and cannot be placed
twice. Continue to the cuts. The same argument within a cut tree
applies at the placement of its root with its own inner cuts.

List the cuts by the **first placement in each subtree**. Once a
subtree starts, it cannot empty before its root appears. Among the
sites already placed, one closest to its root must still be needed by
an unplaced parent. Its root then stays through the placement at the
top. Thus the build of cut number i+1 through its root has at most
S−i places, regardless of how many later cuts have started too.

This allowance suffices for cleaning the cut tree. At the placement of
its root, clear everything underneath immediately. To see this is
possible, make the same change for each inner cut first, deepest first.
Then the remaining descendants form exactly the unpaid group and its
fringe. Lift parents before children, leaving the group's root. Each
unmarked lift has its children. A cut root costs one, already in the
budget. Drop the postponed lifts from the old order. A cleared site
cannot be needed outside this tree, since only the root feeds the
parent. Thus this change never increases the stock at any placement,
even if the original lifts took place after other branches freed space.

## Counting and attaining the price

After i cuts let m be the remaining uncovered leaves, initially 2^h.
The top tree has m+i leaves and 2(m+i)−1 sites. If it fits, the remaining
cost is zero. Otherwise try every height j from 1 through h−1 with
2^j ≤ m. Pay the optimum clean price for j in S−i places, plus one mark,
then continue at i+1 and m−2^j. The minimum over feasible continuations
is exact. An empty set of continuations means impossible.

For attainment, lay out the cut intervals in descending size. Each
starts at a multiple of its own width and hence is a whole subtree.
Build them in the original list order, keeping just the cut roots.
Fill the top tree from the leaves upwards, using the roots already
present. Clear downwards as above. At every cut the internal root has
lost its children, so its lift really costs a mark.

[CutPrice.v](CutPrice.v) proves a lower bound on **all recursive lists**
and the four numerical exclusions. Its examples_on_boards theorem compares the costs of the actual numbered plays with every list at the two stocks. The reduction from plays above is
a paper proof. The table caps prices at 100 and covers stocks through
16, sufficient for those exclusions. Each continuation needs at least
one more slot for its cut, as proved by the lemma space. The Coq table
also allows some unnecessary choices, including lists that continue
when the group would fit. None can beat stopping at cost zero.

[cut_price.py](cut_price.py) evaluates the unrestricted recurrence.
It rejects stocks below the ordinary reach minimum, tries cuts in
every order and uses the binary digit sum of m as a lower bound on
the remaining leaves of the pruned tree. Each such leaf contributes
one power of two to m, and binary carrying can only reduce their count.

## Testing the proposed split

At full speed a positive budget can clean the first child, place the top
during a round trip on the second child, then pay to lift the first
child. For height at least two the second child either costs a mark to
lift after a clean build, or lifts free. In the free case its whole last
group must be present at the turn. Apply the same recurrence with the
last load limited to S−2, since the first child and top need two places.
Earlier groups can still use S−1. After the charged lift the return has
S−1 places as well. This proves the two alternatives in crossed.

The unrestricted and split calculations give the same **least positive
budget** at all 476 stocks tested, heights 2 through 12 and stocks from
h+2 through min(N,64). The positive qualifier matters when the whole
tree fits. The [all-height argument](../../../monograph/greedy_cuts.tex) now proves
this equality at every feasible stock, for heights at least two.
It leaves MARK-BLOCK at other speeds and MARK-SPEED's marginal question open.

## The first cut at full speed

[Greedy.v](Greedy.v) uses the same layout as CutPrice.v, with no fuel,
height cap, stock cap or price sentinel. The sorted list has one entry
per cut. An entry of height j covers 2^j leaves. An ordinary leaf
contributes one to z and costs nothing. The proof uses three facts.

1. An extra place saves at least as much on a taller cut. See shift,
   swap and order. These compare the recursively computed prices before
   using any claim about optimality.
2. Three adjacent cuts of equal width, or a pair of width w starting
   with more than 2w places, can be shortened without a higher price.
   The rest of the list gets the freed place. See shorten.
3. For each power p, if all widths are smaller than p and their sum
   plus z is divisible by p, their sum alone is at most p in a sorted
   list admitting no such replacement. See packed. With fewer than
   half the leaves uncovered, first forces a half-tree cut.

Theorem bound extracts the list and proves the lower bound. Theorem
build constructs an attaining list. For height j+1, left_first supplies
the two pieces, the left at full stock, the right with one place
occupied. The price includes a paid lift of the left child, so it is
one when the unforced optimum is zero. Lemma two assembles the pieces.
The move-to-list argument above is separate from this kernel proof.

[greedy.py](greedy.py) uses these equations to compute a price without
enumerating cut orders. It also emits numbered toggles with or without
a forced first cut. At height 133 in 135 places the price is
376205995001444507797161856067087624787 marks. This evaluates the
recurrence only. Expanding that play would require 2^135−3 moves.
[Independent board checks](../../../tests/test_greedy_cuts.py) replay
both constructions on the 476 earlier cases and around the transition
to zero marks. They also compare smaller final allowances against the
unrestricted search.

Run from the repository root

```sh
python research/uncomputation/tree_marks/cut_price.py
python -c 'import scripts.check_closure as g; print(g.replay_mark_split(g.ROOT))'
python -c 'import scripts.check_closure as g; print(g.replay_mark_growth(g.ROOT))'
```
