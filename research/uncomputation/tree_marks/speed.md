# How many paid lifts buy the fastest possible clean finish?

Start with S empty places. A complete binary tree of height h has
N = 2^(h+1) − 1 sites. Put a penny on the root and return every other
penny. Doing that in 2N − 1 moves means placing each site exactly once.
Let F(h,S) be the least number of marks that makes this possible.
Conversely, π(h,e) is the least stock that suffices at budget e.

## Two predictions that failed

The proposed formulas were π(h, 2^m − 1) = 2^(h−m+1) + 2m − 1 and
π(h, 2^m) = 2^(h−m+1) + 2m − 3 for h − m ≥ 2. Both fail even if each
child has to run in one block. Here are two schedules.

| h | m | Allowed marks | Predicted places | Places used | Marks used | Moves |
|---|---|---|---|---|---|---|
| 7 | 5 | 31 | 17 | 15 | 31 | 509 |
| 8 | 6 | 64 | 17 | 16 | 60 | 1,021 |

[Earlier.small7 and Earlier.small8](Earlier.v) replay the moves by site
number. The first tree has 255 sites and the second has 511. In each
case the schedule reaches 2N − 1, so saving any more moves is impossible.
The schedules only give upper bounds on the stock required. The second
one leaves four of its marks unused.

[The search](fastest.py) considers what a child hands back. It can
leave its root together with the support that lets us lift that root
later for free. Or it can clear the support now, leave one penny and
budget a mark for its later lift. In either case the places left in use
are unavailable to the sibling. Keep the cheapest construction for
each number handed back. At the very top the last penny stays, so its
lift never enters the bill. The search gives witnesses. A lower bound
must still cover plays that interleave the children.

## A bound for every height

For h + 2 ≤ S < N, the following inequalities hold at the same time.

    (N − S)/(S − 1) ≤ F(h,S)
    2^h ≤ S F(h,S) ≤ 24 · 2^h

Thus F has order 2^h/S uniformly over this whole range, even at the
smallest feasible stock. If S ≥ N then F = 0. These estimates give
neither the best constant nor a ratio tending to one. In fact at
S = N − 1 exactly one mark suffices for h ≥ 2 by the one-mark
[construction](gaps.md), and at S = 2^h + 1 one mark still suffices
for h ≥ 2 while 2^(h+1)/S tends to two.

**Lower bound.** Each group in the [gap proof](gaps.md) must fit in
S places because there are no repeated placements. The root group
covers at most S sites. Each additional group contributes at most
S − 1 new sites because it shares its starting penny with the group
above. So N ≤ S + F(S − 1). Since F ≥ 1 when S < N, we get
2^(h+1) ≤ S(F + 1) + 1 − F ≤ 2SF. This argument includes all
interleavings.

**Construction.** If the whole tree fits, place the sites in descending
order of their labels and lift all but the root in ascending order.
Otherwise clean the left child with S places. Clean the right child
with S − 1 while holding the left root. Place the parent and pay to
lift both children. A non-fitting tree in the stated range has height
at least two, so both children have missing support. If they used p
and q marks, the total is p + q + 2. This construction uses only
numbered moves. It makes no assumption about an optimal order.

**Why it saves enough.** Write B for the marks used by this construction
plus two. At a split B is the sum of the two child values. Write
d = 3S − 2h. On the left d increases by two. On the right it decreases
by one. For d ≥ 4,

    1/(d + 2) + 1/(d − 1) ≤ 2/d.

Clearing the positive denominators gives d ≥ 4 again. Since S ≥ h + 2,
d ≥ S and d ≥ 6. We prove B d ≤ 24 · 2^h by induction with the
extra condition S < 2^(h+2). It holds at the top and passes to both
children whenever we split, since a split means S < 2^(h+1) − 1.
Where everything fits, B = 2 and 2d ≤ 6S < 24 · 2^h. At a split,
apply the two child bounds with 2^(h−1) and add them using the
reciprocal inequality. This proves the upper bound.

[Speed.order_of_growth](Speed.v) checks the inequalities on the book's
board rules. Its lower half holds for every play of the specified length.
Its upper half constructs such a play within budget. The unresolved
marginal question asks whether the time saved by another mark can
increase at any stock or height, for either visits or clean finishes.

## Replay

From the repository root run

```sh
python -c 'import scripts.check_closure as g; print(g.replay_mark_growth(g.ROOT))'
```

This builds the Coq sources in an empty directory and checks them with
coqchk. The [tests](../../../tests/test_fastest_clean.py) generate both
numbered lists again, compare every entry, count placements, lifts and
peak stock independently, and compare attainment of the move minimum
with all 225 measured budgets.
