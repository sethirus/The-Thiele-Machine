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
