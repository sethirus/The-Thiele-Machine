# Which boards can a single paid lift buy?

The remark after the last-penny proposition reports a complete search at
height seven. This is a new enumeration of that finite set. Its result can
be checked without relying on an old run log.

| Height | Places | Root reachable with no mark | New boards with root after one mark | Least marks for root alone, if at most one |
|---:|---:|---:|---:|---:|
| 6 | 8 | 0 boards | 12,406,220 | More than one |
| 6 | 9 | 4,898,407,745 boards | 1,286,560,133,155 | 1 |
| 7 | 9 | 0 boards | 0 | More than one |

At height seven the last row covers 466,725,768 arrangements attainable
without a mark and 138,939,147 additional arrangements attainable with one.
These represent 9,939,250,720,809,909 and 753,851,516,648,194 numbered
boards respectively. A reach at height seven costs at least two marks.
The matching construction comes from the price theorem.

## Reproduce

From the repository root, run

```sh
python3 -c 'from scripts.check_closure import ROOT, replay_census; print(replay_census(ROOT))'
```

[The search](census.cpp) uses about 2.1 GiB. [The transcript](census.txt)
has one row for each supply from three to nine and each positive height
through supply minus two. After supply and height come four pairs of
counts. These count arrangements up to left-right exchanges, numbered
boards, numbered boards holding the root, and numbered boards holding
only the root. Each pair gives first the free set and then the additional
boards. A board reachable at both costs contributes once, in the free set.

## Why the count is exhaustive

Order the two child boards by number of pennies and then by their own
rank. Each equivalence class under exchanges of siblings now has one
description. For unequal loads, all pairs form a rectangle. For equal
loads keep only the triangle including its diagonal. A root bit and
the two child ranks recover the class recursively. Numbering the boards
multiplies the two child multiplicities, with another factor of two
exactly when the two classes differ. At every load the total over all
classes, including unreachable ones, must recover the binomial count of
subsets of that size. At height seven the nine-place calculation
considers 952,348,398 classes in all.

Lift each occupied penny in turn. A leaf or a parent with both children
down gives a free edge. Otherwise the lift is paid. These are all moves
because placement is the reverse of a free lift. Exchanges preserve the
price and legality of each move. After reaching any representative, an
exchange that maps the proposed source onto that representative also
maps the proposed move to one available there. Induct along a path
to see why combining edges between classes invents no plays.

Join all free neighbours. A board at capacity can only lift. Join its
free exits together and store just their common component. If there
are no free exits the board is isolated for free moves. A paid lift
cannot land on a full board, so such a board cannot be reached with
one mark either. This is why the component array can omit the entire
last layer. Seed the paid destinations only from the free component
of the empty board. Their free components, together with that original
component, are exactly the boards reachable with at most one mark.
The root bit and final load decide the two endpoints separately.

[Literal board searches](../../../tests/test_mark_census.py) compare all
eight counts through height three with no symmetry in the search. A
separate forward search by child pairs agreed on all 27 rows through
height six. It exceeded its memory allowance on the last row. The full
replay uses the component method above.

## Which conclusion uses which check?

* The enumeration gives the negative test at seven and the visit and
  clean tests at six. It does not time the plays.
* [The direct replay](../../../monograph/checks/ch22_wide.py) constructs the
  spare-place clean plays at heights 6 through 9 and visits at 5 through 10.
  [The statement in Coq](../decomposition/stem/TreeLaw.v) distinguishes
  the one-spare clean bound through 132 from the minimum-room visit
  prices through 133. Its two lower bounds continue above the printed table.
* For a visit with h+2 places the proved prices are h−5 at 6 through
  35, h−4 at 36 through 66 and h−3 at 67 through 133. In contrast,
  with h+3 places even the clean endpoint costs just one mark at 6
  through 132. Thus “about a mark a level” describes the printed
  range. The census gives no matching all-height asymptotic.

[The Coq proof](Census.v) checks the graph arguments independently.
`quotient` assumes that any move transfers to a representative of the
same class at the same price. Here the corresponding permutation of
numbered sites transfers the move, with the root fixed. `compress`
assumes every free exit from a full state goes to a smaller one. Each
move toggles one site, and a full board admits no placement.
`single` shows why the two free components joined by one paid edge
give the complete budget-one test. This proof works with arbitrary
graphs satisfying those hypotheses. The concrete ranks and counts
are a finite C++ computation checked separately.

The last theorem, `priced`, applies the same one-edge decomposition
to the Thiele certification rule. Suppose an initially false certificate
is true at the end of a run costing at most one. The free prefix cannot
raise it. The free suffix cannot raise it either. Therefore the paid edge
itself takes false to true. Conversely any such edge joined to the two
free paths gives the required run. No monotonicity assumption is used.
A mark on the tree pays for lifting without support. Reaching the root
can be free, so that endpoint alone is no such certificate.
