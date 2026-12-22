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

Chapter 22 and the second part of *Workings* give the penny construction and the price list.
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

### Where can I spend that mark?

With three pennies I can spend a mark in the first gap and buy two
squares. Wait until two of my pennies have to stay put and the same
mark buys me nothing there. Why does it matter where I spend it?

At full pace there is no second placement on any square. Suppose I
take off the penny on 4 and then take the one on 5 off for free. What
held 4 when I picked up 5? So if 5 has to come off for free, 4 must
still be down when 5 comes off. Work backwards along the whole row of
free lifts. Stop at the first paid lift, including its square.

[Gap.v](Gap.v) checks this against the actual move list. Between the
previous survivor and the next, cut just **before** each paid lift's
square. When the first square beyond a piece goes down, the whole
piece is still there. The i earlier survivors are down too. That
leaves at most S−i−1 places for the piece. With t marks there are at
most t+1 pieces. Add the closing survivor and the gap spans at most
S−i + t(S−i−1) squares. A gap containing just its closing survivor
works too.

### How many comparisons?

[Orders.v](Orders.v) puts the factorials for three, eight and twelve
cards between consecutive powers of two. The information floors are
3, 16 and 29. The eight-wire network check also runs all 40,320 orders
through both the 19- and 24-comparator constructions. This proves
that those sizes suffice. The stronger minima of 19 comparators and
30 adaptive comparisons for twelve cards retain their separate citations.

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

## Where do the clocks first disagree?

Start both clocks on an empty desk. Stop as soon as you can point to the
answer by itself in a single place. The other places may still be full.
For instance, answer 29 in the five-register play sits beside 28, 26, 14
and 22. Asking for four blanks would change the race.

Take each answer number in order, starting with one. Look up its first
arrival in the register game. For answer number k add the first k entries
of the penny price list.
For answer seven with three places those prices add to 13. The register
also takes 13 ticks. If adding registers into each other costs nothing,
seven takes 12. Keep those rules separate.

[ClockComparison.v](ClockComparison.v) checks the two minima at each
index. A shared prefix has no gaps because its indices are constructed
from the integers one through its length. At two, three and four places
that prefix runs right to the last reachable answer, respectively 3, 7
and 15. At five places it runs through 28. Here are the remaining pairs.

| Answer | Register ticks | Penny ticks |
| ---: | ---: | ---: |
| 29 | 89 | 91 |
| 30 | 97 | 99 |
| 31 | 105 | 109 |

The four-place implication takes the result of the extracted distance
checker. The five-place implication takes precisely the statement
proved by `KernelReplay.five_exact_replayed`. The five-place job rebuilds
every layer through 104. A shorter clock for reaching an answer leaves
open how long it takes to clear the desk, even on that same strip.

For the tree the three distance tables use seven, eight and nine pennies.
At seven the first column of the checker uses 241 as a lower bound.
That number alone could never tell us that zero marks are impossible.
The separate proof `TriangleFive.tree_five_needs_a_mark` does that job.
The two other tables test the fastest pace at heights four and five.
The exclusions for heights five and six also need the three forest
proofs in `pace_groups.v`. These checks cover T22 and T27. The longer
list of intermediate rooms in the specification has its own review.

## Why the arithmetic matters

If doubling a weight w gives a number with inverse d, then wd undoes
doubling. So for outputs u and v, multiplying their sum by wd recovers
the first input, and multiplying their difference by d recovers the
second. [Butterfly.v](Butterfly.v) checks both directions in a commutative
ring. There is no division by a possibly noninvertible number. For example,
modulo 15, a weight of 2 works with d equal to 4, but a weight of 3 fails.
With weight 3 the inputs (0,0) and (0,5) give the very same pair.

### The walk and its five reading rules

For the printed mix-walk and mix-read statements use a canonical basis in
descending leading coordinate. Its tail is the kernel of the top coordinate.
Replacing a top representative by another adds a tail vector. Clearing the
lower free mask sends the difference into the lower frozen space by
frozen_is_cleared. Both choices therefore generate the same next span.

1. Projection, support and rank use frozen_is_cleared, frozen_not_free,
   untouched_is_free and length_fr.
2. free_stays_free gives inclusion. Apply it to the old reach plus one and
   use freeb_le_reach to compare reaches. Clearing the old mask before the
   larger one gives the same projection (clear_twice). The new span is the
   image of the old frozen span with at most one generator added. With a
   blank place there is no new generator. frozen_growth checks both bounds.
3. free_vector_changes_nothing covers arbitrary vectors on free coordinates.
4. one_more_register_lifts_the_reach gives the full increment.
5. cut_keeps_frozen works above the frozen top, and at every cutoff when
   the frozen space is zero. empty_truncation excludes a pinned top in the
   latter case. For a nonempty frozen basis peel gives the leading pivot,
   its pinned status and the lower frozen basis. span_tl_bit makes every
   lower vector zero there. Adding the pivot changes that bit to one,
   so the tail is exactly the claimed kernel.

## Can I get from this board to that one?

Use the same numbered squares and the same number of registers on both
sides. In this question rows can be added to one another, so a board is
the space they span. No erasure is allowed. The second part of *Workings* asks “Can you
actually get there?” The specification splits the argument into
`mix-play` and `mix-normal`.

[FreeWalk.v](FreeWalk.v) uses the query relation of
[ch22_mixexact.v](../../monograph/checks/ch22_mixexact.v). A walk
checks all board dimensions, all coordinates and the number of every
query. Zero is the input, never an answer bit. Moving between two
different bases of the same space takes no query.

* Playing a board down, (i). `carry_query` inserts the same word in
  both spaces. Adding a dependent word can leave the space unchanged.
  The old predecessor is still available. `carry` charges at most
  one more place throughout a walk.
* (ii). `ladder` first reaches the square before the halfway point,
  puts down the halfway penny and undoes its approach while carrying
  the penny. That gives the next climb a new starting point.
  `free_predecessor` and `reach_tight` use exactly the larger of
  the frozen top and the requested square as their coordinate limit.
  A zero climb needs no move.
* (iii). `descend_tight` uses only the original board's top.
  `change_free` treats a pinned word one bit at a time. In the loose
  case `toggle` undoes the entire approach, including lowering the
  other rows. The changed word stays beside them on the way back.
* (iv). `spare` takes that very walk with one more place available.
  Invariance gives the same frozen board at the larger allowance.

For the normal form, `stable` proves necessity. For sufficiency,
`normal` joins one descent to the reverse of the other. `blank`
specializes this to a blank start. `ceiling` rules out every larger
whole answer and `attain` supplies a walk when the computed reach
is between one and the paper's end. `two_components` checks both
directions on one register and two squares. This result concerns
reachability. It gives no shortest time and makes no promise about
the contents of individual named rows.

The price rule has a consequence here. Suppose a machine represents
each board by a state, and each allowed query by an instruction that
takes its price as zero. On any walk a false certification must stay
false. Now read the walk backwards. If the two ends had different
readings, one direction would raise a certification for free.
`FreeWalk.frozen_reading` therefore makes that reading constant on
each frozen part. A whole answer that comes and goes on the walk
cannot itself serve as that certification.

## Can we put every register back exactly?

For the narrower query rules in the book, name the rows A, B, C and
so on. Suppose the last row holds 2 mixed with 4. It matters whether
that pair is in A or C. The proof about spans above cannot tell you.
The argument in Chapter 22 and in the specification under “The book's
machine” keeps the names. It forbids both wipes and row additions.

In [NamedRows.v](NamedRows.v), a query toggles one label and a new
label goes at the front of a list. No label occurs twice. List order
simply records arrival order. The proof keeps even that extra information.

* `prepare` works before the first removal from a mixture. Pick any
  member of any mixed row. Either it could have been omitted already
  or a second run has it alone and agrees on every blank and single
  row. In the second case lifting it there suffices to finish the first
  run with just that member missing.
* `new_mix` starts the second run just before the first mix. `advance`
  keeps doing the ordinary moves in the second run and skips fresh
  mixtures. `reverse` justifies undoing an ordinary move after the
  lift. Its support never depended on a mixed row.
* At an actual cancellation the required support is present.
  `finish` can therefore perform the lift. Induction on the queries
  gives `normalize`. The resulting run remains legal by `executable`.
  It may take longer.
* `pennies` follows the oldest occupant of each nonempty row. It puts
  a penny on the strip for the first copy and lifts it for the last.
  `meter` runs the same strip moves through the certification system
  with no merge charge. `ceiling` applies the strip bound to any
  prefix, including the case of one register.
* `project` drops all queries above a chosen limit. `retained` shows
  that every lower whole answer stays whole in its own named register.
  These two statements apply to the original run, before any rewriting.

## Why the reach alone cannot price a wipe

Give me four places and the two words 8 mixed with 19, and 15 alone.
The frozen answers are 15 and 8. If I drop the whole 15, the one
remaining mixture freezes at 19. I can reach 26 where I could only
reach 18 before. The increase is eight, twice the usual four squares.
`FreeWalk.one_mark` checks the two bases, the inclusion, the loss of
exactly one dimension, both frozen parts and both reaches.

The wall proof uses the history from the empty board. In
[ch22_mixexact.v](../../monograph/checks/ch22_mixexact.v) the invariant
`inv` keeps the reach, the limits on anchors, the top square and the
frozen squares together. `inv_zero`, `inv_query` and `inv_mark` give
`play_inv`. A mark can keep the same board. `wall_le` justifies a
budget even when a play uses fewer marks. `query_split` and
`a_swap_is_a_query` check the two descriptions of a query. The wall
proof uses `cut_keeps_frozen` for the extra place. The separate walk
proof gives actual paths. `prun_run` and `run_play` carry the attaining
plays into the larger game. The proofs of the minimum number of marks
apply between successive walls, including targets short of the next wall.

The Python check covers every subspace on the small strips and samples
larger ones up to six registers. From blank it visits two registers
through five marks and three registers through three marks. The C++
replay extends the three-register calculation to four marks. Eighteen
squares suffice since the highest whole answer is 17 and even a touched
square lies at most one farther. Among 279,482 boards in 6,444 frozen
classes, here are the counts at the first budget that buys each board.

| Marks | New boards | Farthest whole answer so far | Farthest anchor so far |
| ---: | ---: | ---: | ---: |
| 0 | 886 | 7 | 0 |
| 1 | 7,372 | 11 | 8 |
| 2 | 26,964 | 13 | 10 |
| 3 | 73,052 | 15 | 12 |
| 4 | 171,208 | 17 | 14 |

The regular replay also tries 40,000 candidate draws each at four and
five registers with seed 1. These are samples. Only the induction gives
a result at every size.
