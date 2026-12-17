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
the [saved lines and file hash](row_play.json) against both files, and
`python research/frame/check_desk_limits.py` for the mathematical replay.
The original arXiv and Dagstuhl endpoints returned HTTP 403 including
on retry. DESK-GROWTH still requires checking the original game paper,
the finer growth literature and finite-horizon automata work. The
comparison makes no priority claim.
