# Where the extra moves come from

A clean finish leaves only the root. On a complete binary tree of positive
height h, let a = 2^h and N = 2a − 1. All N sites have to be placed.
Every placement after the first at a site costs two more moves over the
minimum 2N − 1. One move lifts the penny and another puts it back.
Call the number of these extra placements X.

## Holding a result for longer

Suppose the play fits in S places. Keep each penny from its first
placement to its last lift, or to the finish if it ends on the board.
At any point each extra penny covers a gap before a re-placement.
There are at most X gaps to cover. Keeping a child down can turn a paid
lift into a free one. It cannot make a free lift cost a mark. Thus the
same final set can be reached by placing each site once, with at most
the original marks and at most S + X places.

[Once.replace](Once.v) proves this for the directed board rules in
[ch22_toll.v](../../../monograph/checks/ch22_toll.v). Its induction
tracks the sites already placed, those on the present board and those
to be placed later. This argument also covers visits that leave other
pennies on the board.

## Charging more than one shortage

Circle each distinct site that ever takes a paid lift. Start a group at
the root and at each circled site. Walk down each branch and include
the first circled site met, then stop that branch. The walk starting at
a circled site starts the test with its children. Count the root group
only once even if the root was lifted for a mark.

Look at the board just after placing a group's starting penny. Every
member of that group is either present or placed more than once in
the play. To see why, follow a path from the starting penny. Its children
are present. An uncircled child still on the board must eventually come
off for free, so its children have been present for its placement and
must be present again for its lift. Any one missing now must return.
When an uncircled child itself has already come off and must return,
its two placements give the two required occasions instead.

So a group of size k charges at least max(0, k − S) repeated sites. Its
starting penny is present and never needs charging in its own group.
After excluding the starting pennies, the groups are disjoint. We may
add the charges even though we looked at different boards.
[Gap.gap](Gap.v) gives the disjoint charging argument.
[Zones.tree_gap](Zones.v) applies it to every height and budget.
Paying several times at one site still starts only one group.

To compute the bound, a branch passes up the number of marks used,
the number of sites still in the unfinished group and the shortage
already charged. A leaf passes (0, 1, 0). Combine the children by
adding their entries and including their parent in the size. Circling
the parent charges the current shortage, uses one mark and passes
just one site upward. Close the root group free of charge for marks.
Minimize over at most the budget. This gives the bound called Ψ.

## Exactly what one mark buys

If a single paid site lies below the root, the two groups together count
N + 1 sites. The paid site occurs in both. Even without a paid site below
the root we may cut at a child for the lower bound. This gives X ≥ 2a − 2S.
One whole child tree, the root and at least the other child belong to the
root group. This gives X ≥ a + 1 − S. [Gap.complete_tree](Gap.v) proves
both bounds together for arbitrary interleavings with at most one mark.

Here is when the bound is attained. For h at least two put n = a − 1.
Assume these two unmarked schedules exist one height down.

* Clean the left child in S places in 2n − 1 + 2 max(0, n − S) moves.
* Visit the right child in S − 1 places in 2n − min(n, S − 2) moves,
  leaving at most S − 2 pennies on that side.

Keep the left root while playing the visit. Place the parent, spend one
mark lifting the left root and run the visit backwards while holding the
parent. [Splice.exact_time](Splice.v) checks the numbered moves, room,
prices and final board. The sum is exactly

    2N − 1 + 2 max(0, 2a − 2S, a + 1 − S).

At height one three places suffice without paying. The two schedules
above exist in particular when S reaches the clean formula threshold and
S − 2 reaches the visit threshold one height down. Use the
[fill argument](../tree_clock_tools/checked/Fill.v) at min(n, S − 2)
places for the visit. When the whole child fits, simply place every site
in dependency order and reverse all but the root for a clean finish.

The [measured cases](../../../tests/test_mark_gaps.py) meet both time
premises in 37 of 43 rows at heights three through six. The other six
need their own clock comparisons. Equality with the lower bound does
not follow just from the ability to finish. At S = a the bound itself
exceeds the unmarked formula at 2S − 1 places by two moves.

## Replay

Run the following from the repository root in the proof environment.

```sh
python -c 'import scripts.check_closure as g; print(g.replay_mark_data(g.ROOT))'
```

The replay compiles the proofs in an empty directory and runs coqchk.
[zone_cases.py](zone_cases.py) proposes tables. [ZoneCheck.result](ZoneCheck.v)
checks coverage of every pair at every level, including both choices
at an internal node, and that allowing more marks never raises the
proposed lower bound. An understated intermediate cost can only weaken
the certificate. A missing case or an overstatement without a valid
dominating entry fails the check. The generated theorems give lower
bounds for each exact spend. Monotonicity gives the same bounds for
at most that spend.

The 46 direct tables cover 225 budgets. Ten have no clean finish.
The lower bound matches 115 of the 215 finite times. The additional
26 height-five tables contain 139 intervals, overlapping the direct
searches. Their two ends agree in 76 cases. The Coq tables certify
the lower ends. [MARK-CLOCK](clocks.md) supplies the independent
searches and child schedules used for the upper ends. Neither count
settles the general block or marginal saving questions.
