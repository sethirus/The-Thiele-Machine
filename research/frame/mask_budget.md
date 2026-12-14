# Two bad votes

Suppose I give a prize for every day on which the watchman
rings by mistake. You'd quite rightly charge me twice if it
happens twice. Now turn a photograph upside down twice. Which
way up is it?

Here is a difference I missed when I counted every bad vote
against the memory. Take the [two jobs](width.md) at a million
rounds with flip probability and margin both 1/4. The card reader
needs exactly **89** positions. For the pair **87** suffice
and **78** cannot suffice. The interval from 79 to 87 is inclusive.
The [printed proof](../../monograph/mask_budget.tex) is ledger
91g. The exact minimum for the pair remains open.

## One ceiling, used twice

A mask m lists which of n wires change. Write P for the actual
law and U for the uniform law. If k places change, the chance
of **that particular mask** is 3^(n−k)/4^n under P and 1/2^n
under U. For any s ≥ 0, put

    l = sum over m of min(P(m), s U(m)).

Write a score f(m) between zero and c on each row. If the
uniform average is at most half, then

    average under P ≤ s/2 + (1−l)c.

Indeed, the part of P in common with s U contributes at most
the entire s U average. What remains has mass 1−l and each
score is at most c. For fewer positions just append ignored
coin flips before using this calculation. Both laws have the
required marginal on the positions we keep.

## The watchman

On each morning use the probability of **silence**, averaged
over the starting card and the reader's own coins, as f.
It is at most one. Fair flips make the card uniform regardless
of the starting card, so the detection requirement bounds
the fair average of f by half. Hence each morning contributes
at least l−s/2 false alarms in expectation. With n = 88 and
s = 3^44/2^88 this exceeds 1/(4 million), ruling out all widths
through 88. At 89 use a fresh zero card and ring at 45 or more
changes. This detects a uniform replacement half the time by
complement symmetry and meets the false alarm budget by the
integer sum below. No independence between alarm events is
needed to add their expectations.

## The pair

At time zero every decoder has Bell score at most c = 1.
Suppose c bounds **every** decoder after j rounds. Fix one
decoder after round j+1. For each mask m write down its Bell
score f(m) after applying that sign change and the scheduled
local work. This is itself an allowed decoder from time j,
since it is a composition of local channels with a particular
fixed sign change. Thus each f(m) is between zero and c.
No one has to learn which change really happened.

Averaging independent fair signs removes every off-diagonal
block on the memory side. Two distinct basis words disagree
at some position. Flipping that fair coin reverses the sign
of the block and cancels it. The resulting mixture of memory
basis words and their conditional reference states stays
separable after local work. On a pure product the squared
overlap with the normalized Bell vector is at most half by
Cauchy–Schwarz, hence also on any mixture. So the uniform
average is at most half. Linearity gives the actual score
under P. The same ceiling therefore updates c to s/2+(1−l)c
for every decoder. The argument needs every part of the
memory passed between rounds to be among the noisy wires.

For n = 78 take three successive blocks. Each uses a fixed
s = 3^(78−k)/2^78. All bounds in this table are strict.

| k | Days D | Lower bound d for l | Upper bound h for s/(2l) | New cap |
|---|---:|---:|---:|---:|
| 39 | 100000 | 7870/10^9 | 852/1000 | 921/1000 |
| 40 | 500000 | 2998/10^9 | 746/1000 | 788/1000 |
| 41 | 400000 | 1113/10^9 | 670/1000 | 747/1000 |

The update fixes b = s/(2l) and multiplies distance to b by
1−l. The right side after D days is b+(c−b)(1−l)^D.
Raise b to h, which increases the result since 1−(1−l)^D
is positive. In each row h is below the incoming cap c.
Now (1−l)(1+d) < 1. Thus the result is bounded above by

    h + (c−h) / (1 + D d + choose(D,2) d² + choose(D,3) d³).

The last cap falls short of the required 3/4.

## Why 87 suffice

Use the odd repetition vote in the sign basis. For each
received word w let a be its majority bit and let u be w if
a is zero and the complement of w otherwise. This is an
invertible rearrangement into a and a note u of weight at most
43. Complementation pairs the 2^87 words, so the notes fit
exactly in 86 wires. Complementary words give opposite bits
and the **same** note. For any fixed mask the two encoded
basis words are still complements. Consequently the rearrangement
acts on their entire superposition, including with a reference,
as either identity or exchange on the answer, tensored with one
fixed note. Take the rearrangement with no extra phases.
Reset the 86 note wires and encode the answer again for the
next vote. Use 87 noisy wires and 86(T−1) single-wire resets,
with the protected reference separate. At the last vote
discard the note and return the answer.

A bad majority exchanges the two basis states. Two exchanges
cancel. With independent masks let q be the one-round bad
majority probability. Counting just zero and exactly two bad
rounds gives score at least

    (1−q)^T + choose(T,2) q² (1−q)^(T−2)
      ≥ (1−Tq)(1 + choose(T,2) q²) > 3/4.

The first inequality follows by the union bound on the
remaining good rounds. Counting zero alone with that bound
would give 1−Tq ≤ 3/4. There is a shorter check. Divide the
run into two independent halves. Even counting just perfect runs
now gives (1−Tq/2)² > 3/4 by using the union bound inside each
half before multiplying. The exchanges explain what the shorter
check still throws away.

This is a difference in the two jobs'
success conditions. It does not establish a speedup for one
implementation of the same job.

## Checking the integers

Use b_i = choose(n,i) 3^(n−i). The numerator of l over 4^n
is the sum of b_i from k through n plus 3^(n−k) times the
sum of choose(n,i) for i below k. The numerator of the bad
vote probability over 4^n is the sum of b_i above n/2. For
89 positions multiply the latter by four million and compare
with 4^89. For 87 substitute that fraction for q above.
The [exact arithmetic](../../tests/test_mask_budget.py)
checks the coefficients both by polynomial multiplication
and by binomial counts. Run from the repository root

    python3 -m pytest -q tests/test_mask_budget.py

## Which facts does the machine check?

[MaskCap](MaskCap.lean) proves the shared score ceiling.
[MaskRound](MaskRound.lean) treats the sign change as a local
channel, expands the measured score and proves the fair bound.
[MaskBlock](MaskBlock.lean) iterates a cap on every decoder.
[MaskSteps](MaskSteps.lean) checks the four-term bound and
[MaskCount](MaskCount.lean) reduces the sums by flip count.

[Exchange](Exchange.lean) identifies the action of a bad mask
using its good complement. [Parity](Parity.lean) passes the
changed joint state through the next channel and proves the
even-vote lower bound with the actual reset count.
[MaskDecision](MaskDecision.lean) connects the inequalities to
the two job definitions. Its three-block theorem takes three
lines of arithmetic as arguments. Its construction uses
1−Tq ≥ 73/100 and Bernoulli's inequality for the half power
of 1−2q. Squaring then gives more than half, so the even count
has probability above 3/4.

Where did the numbers on those three lines come from?
[MaskIntegers](MaskIntegers.lean) clears the denominators, proves
the resulting sums equal the original probabilities and checks all
six integer totals by reduction in the Lean kernel. One position
splits each row into two. The sum of their smaller entries cannot
exceed either original entry. [MaskPadding](MaskPadding.lean)
uses this fact to cover every smaller width, including zero.

[MaskNumbers](MaskNumbers.lean) supplies the three lines.
[MaskCards](MaskCards.lean) gives the two working protocols,
excludes readers through 88 and proves that 87 works in just
one of the two jobs. [Million.bounds](Million.lean) states the
result directly for both least widths. It takes no arithmetic
premises. The same file checks the printed bounds on q and the
two half runs. The [rational tests](../../tests/test_mask_budget.py)
also check the rows and each smaller width independently.

    (cd monograph/checks/lean && lake build ThieleBook.LastLayer)
    python3 research/frame/check_masks.py
    python3 -m pytest --strict-backends --require-passes -q tests/test_mask_budget.py
