# What does one more erasure buy?

Suppose you have three places to write and the previous answer is what lets
you write the next one. How far can you get? It matters what you ask for
at the end, and what you allow in a place along the way.

| With three places | No erasure | One erasure |
| --- | ---: | ---: |
| Reach an answer at full pace with pennies | 6 | 8 |
| Reach an answer with pennies, taking as long as needed | 7 | 9 |
| Leave just that penny on the strip | 4 | 6 |
| Hold a whole answer in the mixing game, with other places still in use | 7 | 11 |

The two sevens are a good reason to try the fourth row again with an eraser.
At zero the two games agree however many places we have. After the first
erasure, mixing has bought an extra stretch of strip. An extra stretch
then has the same length in either game.

## Which trips fit the clock?

Chapter 22 and Appendix I give the penny construction and the price list.
The specification proves the pin rules, the cut, the recipes for reaching
and clearing, and the sorted prices. The paper repeats the cut and both
recipes with their prices. Here is the step from a count of inexpensive
entries to **every** target at full pace.

With S places, the first S squares take S placements. After that, the price
list for a budget of M marks is in increasing order, allowing ties. Exactly
S(S+1)/2 + (S−1)M entries cost at most two ticks each. So if N lies between S
and that count, its cheapest trip takes at most S + 2(N−S) ticks. It also
takes at least that many. On any trip we put down at least N pennies and
pick up at least N−S. Equality leaves no room to put one down twice or
carry on after reaching N. Beyond the count the full-pace ceiling rules
out the trip. This proves the budget test in both directions. At S = 1
the count stays at one however many marks we offer.

[StripChecks.v](StripChecks.v) proves this using the count and construction
from the same price theorem. It also checks the middle lift on the jammed
board and the cost of the seventh square. A mark can raise the *free reach*
by three there. The wall number rises by only two.

## Which answer have we actually got?

[BoardChecks.v](BoardChecks.v) follows a board's legal queries to a table
whose penny positions distinguish every pair of vectors in its span. Every
whole answer must occur among those positions. If the span is generated
by whole answers, those positions span the board too. Both spaces have
the same dimension and the first is contained in the second. With just
one place any proper reduction of the board leaves it empty. Even a paid
move then leaves a board with a free history.

[WordChecks.v](WordChecks.v) goes the other way. Replace each label by
the actual answer and each sum of labels by the bitwise exclusive or
of its answers. For a finite play choose a cutoff beyond every queried
index. The value of a sum is the sum of the values. A query reads a
separate register holding the required answer, and erasing still gives
zero. Induction transfers the construction, with the same erasure count,
to any step function. Two labels may give identical words. The construction
still works. The ceiling concerns the labels. If the step always returns
zero, looking for the value zero alone would finish before the first move.

## Replay

Run `python3 research/frame/check_strips.py` from the checkout. Each review
names its own results. The shared build checks the assumptions of their
union, rechecks the compiled modules with the Coq kernel, and runs six
chapter examples as separate checks. The examples include rounding and
the arithmetic behind the butterfly graph. Only the proofs carry the
claims beyond the examples. The middle of a strip, an individual clock
record and the general tree problem have separate entries in the register.

## The extra ten ticks in T15

Ten pennies, a million links. Full pace takes 1,999,990 ticks. Two ticks
per link give us ten ticks more. Could that buy back one erasure?

With 111,104 marks, the number of entries priced below four is
55 + 9 × 111,104 = 999,991. They cost 100 + 18 × 111,104 = 1,999,972.
We still need nine entries costing at least four each. That takes us
to **2,000,008**, eight ticks too late. With 111,105 marks we can
already make full pace. Both readings of the deadline require the
same minimum.

Here is the calculation for all the deadlines. Pick a price v. For the
starting list and for one extra copy of the list a mark supplies, count
the entries cheaper than v, add their prices, then count the entries
costing at most v. Those are the three numbers in each group below.

| v | Starting list | Each mark |
| ---: | ---: | ---: |
| 2 | 10, 10, 55 | 0, 0, 9 |
| 4 | 55, 100, 175 | 9, 18, 37 |
| 8 | 203, 748, 385 | 43, 166, 93 |
| 18 | 642, 5710, 707 | 164, 1536, 183 |
| 44 | 990, 14772, 1002 | 255, 3792, 256 |

Add the second group M times to the first to get A, B, C. When
A ≤ 1,000,000 ≤ C, the exact time is B + v × (1,000,000 − A). We
take every cheaper entry and fill the rest at v. For a lower bound
we can use that same expression when C falls short, since nothing
remaining costs less than v.

| Deadline | Marks M | v | Exact time at M |
| ---: | ---: | ---: | ---: |
| 1,999,990 or 2,000,000 | 111,105 | 2 | 1,999,990 |
| 3,000,000 | 55,549 | 4 | 2,999,998 |
| 4,000,000 | 22,467 | 8 | 3,999,998 |
| 6,000,000 | 11,232 | 8 | 5,999,828 |
| 10,000,000 | 5,646 | 18 | 9,999,418 |
| No deadline | 3,903 | 44 | 14,979,728 |

Try M−1 with the same v for rows two through five. The lower bound
exceeds each deadline. The first row uses v = 4 for that check. In the
last row the reach limit 1,023 + 256M already rules out one fewer mark.
[DeadlineChecks.v](DeadlineChecks.v) proves the counting rule and
attainment. Both editions now print [the calculation](../../monograph/million_links.tex)
and [the comparison with Bennett](../../monograph/why_three.tex).

## Where the pennies have to be

Imagine stopping halfway through a list of jobs. Which finished jobs
still have a customer further down the list? Leave their pennies in
place. If there's room for those and one more at every cut before a job,
we can do the next job. With marks available for discards, each job
is done once and each penny except the last is lifted once. This meets
the floor of twice the number of jobs less one, for a target that needs
every job. [GraphBudget.v](GraphBudget.v) checks the cut condition
against the construction. It also checks why ignoring the first part
of a square grid gives a legal play on its last triangle. A lift that
cost a mark can become free when we drop a prerequisite.

For the complete tree the clock calculation and the move list were
written separately. The proof now identifies their counts at every
height, down to the choice of the first threshold that fits. This gives
the quadratic bound on the actual clean walk, and the sharper bound
through height 133. The exponent belongs to that walk. Whether some
other walk is faster is a separate question. The proof uses the room
specified by the threshold formula. Minimality of that room is cited
separately in the book and still needs its own review.
