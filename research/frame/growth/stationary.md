# How two settings on paper can require 1,747,626

The fractional test in [92i](reserve.md) passes with three settings.
Can the same error occur with two? Yes. For the arrival lists below
two is the exact cutoff. The number of whole settings can already
grow exponentially there.

## Which buttons are covered

There are n open places and one shut place. All are allowed starts.
Button i shuts i, sends every member of list i to i and fixes the
remaining places. Lists have no repeats, omit their own index and
include only open places. Every open place occurs on exactly two
lists. Each button has two tickets. Give it price one and read the
shut flag. Draw an arrow from x to each list containing x. Assume
every open place can reach every other in this directed graph.

For a reserve u, list i needs the sum of its incoming weights to be
at most twice u(i). Summing uses every open weight twice on each
side. Hence all inequalities are equalities. At shut the sole other
arrival on button i is i, so the maximum open weight suffices there
and is necessary. At every other output there is at most its own
unchanged input. This verifies all the inequalities of 92g. For
integer weights one can use the fixed wiring of 92i, numbering
arrivals consecutively and dividing by two. Give inactive settings
their own unchanged outputs.

If the fractional maximum is less than two, no list has length one.
Its only arrival would weigh twice its destination, hence at least
two. No list is empty. There are exactly 2n entries, so all lists
have length two. Then one whole setting suffices. This conclusion
uses the list counts and all starts. It need not hold for arbitrary
buttons.

## Three ways to normalize the same vector

Let T(i) count the ways to choose one outgoing edge from every
vertex except i so that every path ends at i. There is at least one,
by choosing edges that decrease distance to i, and at most 2^(n−1).
Then 2T(i) equals the sum of T(x) over arrows x to i. Indeed, add
one outgoing edge at i to a tree ending there. This gives a connected
map with a unique cycle through i. Cut instead the cycle edge that
enters i. This gives a tree ending at its predecessor x, with the
removed arrow x to i. The two cuts invert each other.

For any positive balanced u, the ratio u(i)/T(i) is a weighted
average of its predecessors' ratios with strictly positive weights.
A maximum propagates to every predecessor, hence everywhere. Write
g for the greatest common divisor of the tree counts.

| Requirement | Open vector | Maximum |
| --- | --- | --- |
| Probability of a stationary walk | T / sum T | max T / sum T |
| Fractional settings with all starts | T / min T | max T / min T |
| Whole settings with all starts | T / g | max T / g |

The last row follows from Bézout's identity. Any multiplier that
makes every count integral must make their gcd integral too. The
integer to fractional ratio is therefore **min T / g**. Whenever
there is a gap, this ratio is at most 2^(n−2), since the fractional
maximum must be at least two. The probability denominator alone
can mislead. A regular walk has uniform probabilities with denominator
n and still needs just one setting.

For the original numbered buttons in 92i, the edges include the
cycle through all open places in order. The last difference in the
displayed integer row has absolute value one. The row is therefore
primitive. Its maximum exceeds 2^m, with n=m+2, so the bound
2^(n−1) excludes even a double copy as the tree counts. Thus the
counts equal the row exactly, and the gap factor equals its first
entry, (2^(m+1)+(−1)^m)/3.

## Reaching the cutoff

For p ≥ 0 take n=p+4. From every vertex draw edges one and two
steps forward around the cycle, then redirect the edge from n−1
to 0 so that it goes to n−2. Strong connectivity survives. The
forward path visits 0 through n−1, and from n−1 one can return
through n−2 to 0. Write a=u(0), D=u(1)−a. The four boundary equations
are

    2a         = u(p+2)
    2u(1)      = a + u(p+3)
    2u(p+2)    = u(p) + u(p+1) + u(p+3)
    2u(p+3)    = u(p+1) + u(p+2).

Every entry from 2 through p+1 is the mean of its predecessors.
The last equation gives u(p+1)=4D. Consequently D is positive.
The successive differences ending at p+1 are D, −D/2, …, D/(−2)^p,
so D=2^p z for a positive integer z in a whole solution. The invariant
u(i)+2u(i+1)=3a+2D up through i=p gives

    3a = (10·2^p − (−1)^p) z.

Take z=1. The right side is divisible by three. The differences
are integral and the recurrence gives u(p+1)=4D by the same invariant.
Use 2a and a+2D for the last two entries. The remaining equality
at p+2 follows by summing. All entries lie between a and 2a by
averaging and 2D ≤ a. Scaling by a gives fractional optimum two
(the first list has length one). Whole optimum is 2a. In particular
the gap factor a divided by the bound 2^(n−2) tends to **5/6**.
This comparison leaves the best constant open.

| Open plus shut | Fractional optimum | Whole optimum |
| ---: | ---: | ---: |
| 5 | 2 | 6 |
| 6 | 2 | 14 |
| 7 | 2 | 26 |
| 11 | 2 | 426 |
| 23 | 2 | 1,747,626 |

The last example differs by one setting from the 23-place example
in 92i. The graphs differ.

## Source comparison and replay

* The [tree-weight theorem](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Probability/MarkovChain/OcinneidePerturbation.lean#L529-L621)
  supplies stationarity, positivity under irreducibility, and
  normalization to probability one. Its root has a formal self-loop
  omitted from the product (lines 274–296). Each allowed tree here
  thus has weight 2^(1−n), the same for every root.
* The [SageMath directed sandpile example](https://github.com/sagemath/sage/blob/6a8ccf05caaac271b2da4cbd3f5403535e0292e6/src/sage/sandpiles/sandpile.py#L2015-L2023)
  uses an integer left-kernel generator, with example (14,5,8).
  For our graph the out-Laplacian is twice the identity minus the
  adjacency matrix. Its primitive positive left-kernel generator
  gives exactly the whole reserve. Sage uses a chosen sink coordinate
  in that passage. Our objective takes the maximum over all starts.
* These passages establish the two relevant conventions. They do
  not decide historical priority for the gap, the families, or the
  machine application. DESK-RESERVE still requires comparison with
  the original period-vector and stationary-size literature.

Run `python -m research.frame.growth.stationary --online` to compare
the [recorded lines and full hashes](stationary.json) with both files
and calculate the table by principal cofactors. Run
`python -m research.frame.check_desk_limits` for the full replay.
[TwoSettings](../TwoSettings.lean) checks attainment, all integer
inequalities and minimality for arbitrary p. The reduction from the
button maps, tree proof and fractional normalization above are on
paper. [The tests](../../../tests/test_stationary.py) check the actual
maps against 92d, including all 81 four-vertex choices of two outgoing
edges. They also count the trees directly on those graphs, independently
of the determinant calculation. The two outside codebases are read
as sources. Neither is required to compile the proof.
