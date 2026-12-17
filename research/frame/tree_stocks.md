# Which clock and which stock?

## The published minimum

I checked two copies hosted by Jakob Nordström. In the
[author copy](https://github.com/jakobnordstrom/jakobnordstrom.github.io/blob/b8be2afde42d62fa19bf9f42dceb68463e06ac00/docs/publications/HardnessApproximationPSPACE_FOCS.pdf)
of Chan, Lauria, Nordström and Vinyals, PDF page 5, §II.C, start empty,
change one vertex per move and require all predecessors for either move.
The price of the graph is the least peak occupancy ending at the
singleton sink. A visit can end with other vertices still occupied.
Theorem 4 on PDF page 8 and the corresponding page in the
[2015 proceedings copy](https://github.com/jakobnordstrom/jakobnordstrom.github.io/blob/b8be2afde42d62fa19bf9f42dceb68463e06ac00/docs/publications/HardnessApproximationPebbling_FOCS.pdf)
give the same minimum for **both** the pyramid and the complete binary
tree. Height counts edges. The pyramid has one vertex at level zero,
two at level one and h+1 at level h. Reversing the row numbers gives
the book's board. For either graph the price is h plus the first
positive index d where g(d) reaches h. Here g(1)=0 and
g(d+1)=g(d)+2^(g(d)+d−1). The first values are 0, 1, 5 and 133.

This supplies the cited theorem in wide-room (iii). The longer version
has different section numbers. The kernel proof starts from the cited
minimum. It does not derive the source's lower bound. Theorem 3 on
the same page concerns a single sink and fan-in two with the persistent
endpoint. For T24 the additional [endpoint reduction](visit_reduction.md)
is essential. That reduction can raise the fan-in.

## From the citation to the book's plays

* [StockIndex.stocks](TreeStocks.v) identifies the least index d with
  one plus the number of changes in the walk's threshold. Both directions
  use minimality. It works at height zero as well.
* For a visit use the parent of height h+1. ParentClock.least_conversion
  removes exactly two slots from its persistent optimum. This yields
  h−1+d(h+1), hence h+2 through height 4 for h positive, h+3 from
  5 through 132 and h+4 from 133 through 132+2^136. The zero-height
  single vertex needs one. StockIndex.visit_minimum transfers the
  citation for each height to this numbered-board result.
* The checks for T20 supply the unrestricted-mark floors and
  constructions in wide-room (i) and (ii). For (iv) use
  [descend](VisitRoom.v) with s=h+1 at child height h−1. The last
  empty child can keep all its moves after that cut while the other
  occupies at least one slot. Its charge is at most the original
  charge. For (v) allowing marks cannot raise the unmarked minimum,
  and even unlimited marks cannot cross the T20 floor.
* [TreeTimes.clean_time and early_visit](TreeTimes.v) connect the cited stocks to
  the explicit walks of tree-poly (i) and (iii). The early walk has
  a spare place except at a threshold for the parent. TREE-PREFIX
  checks the converse as well. T25 and T25b check the clock, the
  estimate through 133 and the quadratic bound. For (ii), the series
  in the printed induction has subtotal 229/243 through 8. From
  9 through 16 bound the tail by the infinite geometric sum starting
  at 3^(-5), with ratio 1/3. For each subsequent block
  2^j < i ≤ 2^(j+1) the corresponding bound is 3/2 times
  3^(j−2^j). These bounds fall by a factor at least 3^7 per block
  starting at j=3, giving total tail below 1/100. For (iv),
  3^200 < 2^317 certifies the decimal exponent. The minimum-space
  statement does not imply that this is the fastest clean walk.

## Which open problem?

In [Sawlani's copy](https://github.com/sawlani/sawlani.github.io/blob/b6d93a59c26e34856568662b8526231eac87696e/RevPebTrees.pdf)
of Komarath, Sarma and Sawlani, dated April 19, 2016, Definition 1 on
page 4 takes the maximum number on the board, starts empty and ends
with the root alone. The height on page 5 counts nodes, so their
height H is h+1. They count configurations including the empty one.
A walk of t moves takes t+1 by that convention. A single vertex
already distinguishes the two clocks. An upper bound of N² moves
therefore gives at most N²+1 configurations and answers their first
question on page 14 with k=2. The next two questions concern arbitrary
trees and shortest optimal-space schedules. Neither follows.

Theorem 17 on page 10 has the displayed sum in tree-poly-reading
in their variable H. Its replacement by H times the largest term
loses information. To see this, bound the nonrecursive term through
height H by B, including initial values. With U the partial sum of
times the recurrence gives U(j) ≤ 3 U(j−1)+B for j up to H. Thus the
time is O(3^H B) with log B = O((log H)^2). The book counts its own
walk directly. The source check locates the question in 2016 and
does not assert that the 2018 journal version has identical wording.

Run `python research/frame/check_tree_stocks.py --online` to verify
all three PDF digests and page anchors and rebuild the Coq proof.
Omit the flag for the offline kernel replay. The hashes and page
checks identify the editions used for this reading.

## What the earlier recurrence already gives

The question on page 14 concerns a *fixed power*. Theorem 17 on
page 10 supplies more information than its final estimate uses. We
can keep that information without adopting any new game rules.
Here is the calculation in the authors' height H. Keep their clock
throughout, including the empty board.

Let U(H) be the sum of the times at heights strictly below H. In the
bracket on page 10 each of the indicated heights occurs once. Extending
it down to zero only increases the sum. A terminal cost that covers
the displayed term is

    B(H) = C + (2H+1)^(3L),       L = ceiling(log₂ H).

Use L = 0 at H = 0. For the first few heights choose C equal to the
sum of their times. The inequality t(i) ≤ 2U(i) + B(H) now holds
for every i ≤ H. Freeze B at this H. Going up one level gives

    2U(i+1) + B ≤ 3 (2U(i) + B).

Starting with U(0) = 0 gives t(H) ≤ 3^H B(H). In contrast, charging
every entry in the bracket at the largest time would introduce a
factor depending on the height at every level.

[EarlierTree.v](EarlierTree.v) checks this implication. It also proves
an integer version of the subpolynomial factor. For each positive
integer d, eventually

    t(H)^d ≤ (3^d · 2)^H.

Indeed B(H) ≤ 2^(C + 3L(L+2)). Write m = L−1. As soon as
m ≥ 10 + d(C+24), the exponent multiplied by d is at most
d(C+24)m² ≤ m³ ≤ 2^m < H. The cube estimate starts at ten and
propagates by doubling. Thus at d = 4 the base 162 is below 4^4,
and eventually t(H) ≤ 4^H ≤ 4N² for N = 2^H−1 vertices.
Finitely many initial heights do not affect the fixed-power answer.

The premise here is the displayed recurrence. It matters that the
underlying construction actually works at the minimum stock.
[TreeTimes](TreeTimes.v) checks the legal walk against the room index.
The book gives an explicit bound of N² **moves at every height**.
Converting that bound to the earlier convention adds one configuration.
The original source supplies the question, the walk comes from Chan
and colleagues, and summing the displayed recurrence already suffices
for the asymptotic implication. This does not establish historical priority.

## Why two lists of times differ

On three consecutive links a split after two costs seven moves.
Splitting after one costs five. Place the three pennies in order,
then lift the middle penny and the first. This works with three
places. At height four the change saves two moves. At height five
the height-four work is performed and undone, saving four.
[The move checker](../../monograph/checks/ch22_wide.py) replays
both choices at the same stock and checks the last board.

| Height in edges | Slots | Book walk | Earlier Coq walk | Minimum clean time |
|---|---:|---:|---:|---:|
| 4 | 7 | 199 | 197 | 155 |
| 5 | 8 | 599 | 595 | 429 |

[The comparison](../../tests/test_paper_clocks.py) reads the book,
the specification and the paper. For each height through six it
selects separate rows for the least visiting stock and the least
clean stock, then checks the endpoints against the Coq statements.
At height six the 402-move visit uses ten places. It cannot replace
the 531-move minimum at nine places. The wider search at eleven and
twelve remains under T35-DIST.

## Another proof of polynomial time

The first question on page 14 has a second affirmative answer in
[Yokoyama Lab's collection](https://github.com/yokoyama-lab/reversible-pebbling/tree/6ee99d6b692ebb57702f49697058593b6686d2d9/projects/tree-pebbling-lean).
I checked the following at revision 6ee99d6b. This comparison establishes
overlap. It does not establish who answered first.

* In [Game](https://github.com/yokoyama-lab/reversible-pebbling/blob/6ee99d6b692ebb57702f49697058593b6686d2d9/projects/tree-pebbling-lean/TreePebbling/Game.lean#L39-L54)
  take B empty. On a tree every genuine step toggles one vertex with
  all its children present. A bound of t allows t+1 boards. The endpoint
  in Mval is the root alone. Rb minimizes the peak independently of time.
  The theorem M_Rb_le_three_pow bounds the minimum time by 3^(Rb−1)
  for any acyclic input for which a play exists.
* In [CBT](https://github.com/yokoyama-lab/reversible-pebbling/blob/6ee99d6b692ebb57702f49697058593b6686d2d9/projects/tree-pebbling-lean/TreePebbling/CBT.lean#L495-L590)
  their height H counts levels. The minimum-stock result cbt_M_le gives
  at most 3^(H+ceil(log₂ H)−1) moves. With H=h+1 this is
  3^(h+ceil(log₂(h+1))). The other two results cbt_M_le_card_pow
  and cbt_M_le_rpow give (N+1)^4 and, eventually for every positive ε,
  (N+1)^(log₂ 3 + ε). These are upper bounds. Neither proof determines
  the optimal exponent.
* At edge height four there are 31 nodes. The level formula gives
  3^7 = 2,187. Substituting the actual seven places into the general
  graph bound gives 3^6 = 729. The book's N² bound gives 961. Its
  counted walk takes 199, and the minimum is 155. None of these
  inequalities picks out the fastest play by itself.

Run `python research/frame/check_tree_comparison.py` with GitHub CLI
access. The check pins three source digests, builds Game, Strat and
CBT in a fresh directory, then checks the four assumption reports.
The December 17 replay used this project's Lean 4.28.0 environment.
All three files compiled unchanged and the four results reported
only propext, Classical.choice and Quot.sound. The upstream project
specifies 4.31.0. This replay covers those results only.

A [separate search report](https://github.com/yokoyama-lab/reversible-pebbling/blob/6ee99d6b692ebb57702f49697058593b6686d2d9/projects/exact-rev-complexity/p5/h8/RESULT.md)
reports 2,789 moves at eight levels with eleven places. At seven levels
it gives 1,001, 783, 723 and 667 at stocks ten through thirteen.
These match the [clean results](../uncomputation/tree-clock.md) at
edge heights seven and six. The replay identifies this report by
digest only. Its authors distinguish their searches from formal
certificates. These clean times cannot certify the first visits of
369 and 344 moves required by T35-DIST.
