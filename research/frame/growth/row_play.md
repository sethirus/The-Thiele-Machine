# Choosing a single table before the deadline is known

The [printed proof](../../../monograph/desk_play.tex) and
[Lean proof](../StationaryPlay.lean) use the same nonempty permitted
starts and positive integer ticket counts as the width calculation.
The initial column for the products has a one at every reachable place.
This may give a head start over the real desk. At most n presses suffice
to reach every such place, possibly by different words.

## Comparison with matrix multiplication games

[Atlas, lines 5–13 and 25](https://github.com/facebookresearch/atlas-lean/blob/37170f320020609a80ef343ebe3b2bbc143e4305/graph/roadmap/TheoryOfComputation/omega-automata-and-games/quantitative-games/matrix-multiplication-games/matrix-multiplication-games.md#L5-L25)
describes the game of Asarin, Cervelle, Degorre, Dima, Horn and Kozyakin,
[*Entropy Games and Matrix Multiplication Games*](https://doi.org/10.4230/LIPIcs.STACS.2016.11).
[Kozyakin's bibliography](https://github.com/kozyakin/kozyakin.github.io/blob/6e21e607a85682845ea1358bd45db2828c7ebf96/en/publications.html#L900)
lists the STACS version on line 900 and the preprint on line 1012.
The source of the comparison here is the Atlas summary. It uses the
numbering of [arXiv version 3](https://arxiv.org/abs/1506.04885v3).

Give Adam only the identity. Restrict Eve's square matrices to the
reachable places. At each destination she can take its identity row or
the incoming row for any one button divided by that button's ticket
count. Choices in different rows are independent, every entry is
nonnegative and the set is finite. These meet the hypotheses described
for constant optimal strategies. For a product of these matrices, the
largest entry of its action on the all-ones column is its maximum row
sum. This differs from the maximum column sum by at most a factor of
the dimension in either direction. Reversing multiplication order
permutes the choices of finite words at each length and fixes constant
words. There is no need to reverse an infinite play.

The game payoff takes roots. For instance a width of one forever and
a width of t+1 have identical limiting roots. An optimal strategy for
that payoff alone need not estimate the width within any fixed factor.
Even the identity gets the optimal root in that linear example.
The proof here selects a particular table using the leading coefficient
of the pole calculation. At a single reachable entry its powers control
every finite product and the rounded width with one constant, including
when the root is one. This does not make the table exactly optimal
at each deadline. The four-place example separates those questions.

Run `python -m research.frame.growth.row_play --online` to compare
the [saved lines and file hash](row_play.json) against all three files, and
`python research/frame/check_desk_limits.py` for the mathematical replay.
The original arXiv and Dagstuhl endpoints returned HTTP 403 including
on retry. DESK-GROWTH still requires checking the original game paper,
the finer growth literature and finite-horizon automata work. The
comparison makes no priority claim.

## Positive starts and rounding

The [archived abstract](../../papers/archive-review.md) of Ievgen
Bondarenko's [Dynamics of piecewise linear maps and sets of nonnegative matrices](https://arxiv.org/abs/math/0606047)
describes exactly the coordinatewise maximum operation used in the
unrounded problem. It reports a comparison written as
`g^n(v) ∼ B^n v` for strictly positive v, allowing B outside the
given family. Check the paper's definition of ∼ and construction of B
before assigning a specific constant, entry or policy to that statement.

Here is the overlap directly. Restrict to places reachable from the
permitted starts. For each button take the pushforward matrix divided
by that button's integer allowance. Include the identity. Taking the
coordinatewise maximum over this small set gives g. Closing the set
under independent row choices leaves g unchanged. Conversely, for
any input column choose a maximizing row at each destination. One
matrix in the enlarged set now attains g on that entire column.
Fix the starting column. At each step choose all the maximizing rows
on the current iterate. By induction and positivity every length t product
is bounded by the t-fold iterate. The first t tables of this **one
sequence** attain the whole column at once, for every t. See
[StationaryPlay.simultaneous](../StationaryPlay.lean) for the reachable
ones column. Each table in that sequence may differ from its predecessor.
The constant table in the next comparison serves a different purpose.

For the all-ones column on reachable places, let U(t) be the largest
entry of that iterate. Put n equal to the number of states and W(t)
equal to the actual width from 92d. The proof of
[StationaryPlay.sameTime](../StationaryPlay.lean) gives

    U(t) ≤ n^n W(t) ≤ n^n K (P^t 1)(y) ≤ n^n K U(t).

The first inequality applies to the maximizing product just constructed.
It lets every reachable place start occupied, at the cost of at most n
extra steps and a factor of n per step. The second uses the stationary
row table P and reachable entry y from the rounded proof. The third
uses the fact that P itself is allowed. Thus the two widths agree up
to fixed factors even with restricted starts and integer rounding.
The middle inequality needs the proof that handles rounding at the
critical rate. Merely adding one unit of error per step could turn
a constant estimate into a linear one.

The abstract of [Asarin and colleagues](https://arxiv.org/abs/1506.04885)
states the game objective and simple optimal strategies for a subclass.
## How much follows from matrix results?

[Kozyakin's annotated bibliography](https://github.com/kozyakin/JSRbib/blob/87a36792a4f72e9160fe16d416f5999570c4298b/JSR%2Bmatprod.bib)
records two closer precedents. These are comparisons with the annotations.
The proofs here use neither as a premise.

* [Blondel and Nesterov, 2009](https://doi.org/10.1137/080723764),
  lines 2393–2406. With independent rows, the largest spectral radius
  of one allowed matrix gives the joint spectral radius. Apply that to
  the enlarged set on reachable places. A button by itself need never
  realize this maximum.
* [Bui, 2022](https://doi.org/10.1016/j.laa.2022.08.029), lines
  3393–3426. The annotation also reports a two-sided estimate for the
  **norm of the largest product**, with an integer polynomial degree.
  For the maximum row sum that quantity is exactly U(t). Thus an estimate
  of this form for the products transfers to W(t) by the inequalities
  above. Here the work is to prove that comparison for the rounded
  machine, construct the wiring at every deadline, and compute the
  [degree](poles.md). The product estimate alone supplies no sockets
  and gives no exact width at a specified deadline.

Clearing denominators can hide the distinction we need to make. The
entry for [Jungers, Protasov and Blondel, 2008](https://doi.org/10.1016/j.laa.2007.08.001)
at lines 9134–9145 describes four growth classes for nonnegative
integer matrices. Multiply every row choice, including retention, by
the common denominator D. [StationaryPlay.clearRows](../StationaryPlay.lean)
checks that each product on the starting column acquires exactly the
factor D^t at length t. Once D exceeds one, even the identity choice alone
puts this family in the exponential class.

Try it on the [two four-place desks](../button_room.py) with two
tickets per button and all starts allowed. In the unrounded calculation
the two open entries remain one. The two shut entries start at one
and have equal value u. The first table updates u to max(u,1+u/2),
the second to u+1/2. Consequently the largest row sums after clearing
denominators are 2^(t+1)−1 and 2^t(1+t/2). Both have base two.
Divide back by 2^t and the first stays below two while the second
grows without bound. Round at each press instead and the actual
widths are min(t+1,2) and t+1. This is why the comparison has to
preserve the polynomial factor even when the exponential rates agree.

Keep the hypotheses on the row family. The entry for
[Varney and Morris, 2025](https://doi.org/10.1016/j.laa.2025.01.013),
lines 17749–17770, reports a finite family with a noninteger exponent
in the wider matrix problem. Finiteness alone does not justify the
degree rule. The annotation does not establish that the example
satisfies our sign and row restrictions. Check the full statements,
proofs and any corrections before drawing conclusions about priority.
