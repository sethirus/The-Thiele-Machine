# When can the next mark save more time?

A mark pays for lifting a penny at an internal site when a child is missing.
Let C(m) be the shortest time to leave just the root using at most m
marks. Compare three consecutive **finite** times x, y, z. Another
mark saves more than the previous one precisely when

    y − z > x − y, or equivalently 2y > x + z.

Here is a restriction on where to look. Suppose a fastest walk at each
of the two outer budgets can be built from two blocks. The middle
walk can interleave the two branches however it likes.

## A comparison at just two endpoints

Use the [clean split](README.md#laws-found-in-the-data). Let L(a) be
the time for cleaning one child in S places with a marks. Let R(b)
be the time for visiting the other child and coming back to empty in
S−1 places with b marks, with at most S−2 occupied at the turn.
At the turn put down the parent, pay to lift the first child, then
finish the return holding the parent. This takes L(a)+R(b)+2 ticks
with at most a+b+1 marks.
The last free place at the turn permits the parent placement. The
paid lift restores S−1 places for the return.

Suppose each child has diminishing savings on an interval of finite
budgets containing its two outer allocations. Empty or impossible
budgets outside these intervals play no role. Then **2y ≤ x + z**.

Write the allocations as (a,b) and (c,d). The second pair has
two more marks in total.

* If c ≥ a+2, move one mark from c to a. The two new allocations
  cost no more in total, since the saving at a+1 is at least the
  saving at c. Both allocations now fit the middle budget.
* The same argument works if d ≥ b+2.
* Otherwise c=a+1 and d=b+1. Cross the allocations to (a,d) and
  (c,b). Their total time is unchanged.

Each new walk takes at least y ticks, even if the fastest middle
walk does something quite different. This proves the inequality.
Thus under the two child hypotheses, an increase in savings would
rule out an optimal split at one or both **outer** budgets. There
is no need to assume that all optimal walks split.

[Marginal.v](Marginal.v) checks the exchange, the inequality and
its contrapositive for arbitrary finite intervals of integer costs.
The hypotheses on the outer optima are explicit. The lemma applies
to any cost table obeying them. It supplies no universal split
theorem for the tree game. A comparison beginning at zero needs
another argument because the split spends one mark. The small
countermodel in the file concerns the logical assumptions alone.

## A tie one can check by hand

At height six with nine places the clean times at budgets 1, 2
and 3 are 723, 605 and 487. With one mark, both children run
without marks and their times are 339 and 382. With three marks,
the winning split gives one extra mark to each child and takes
221 + 264 + 2 = 487 ticks. Giving just one child the extra mark
saves 118 ticks on either side. Both middle allocations take
605 ticks. The exhaustive search also checks that interleaving
cannot improve on that number for these particular budgets.

## How far the measurements go

Two of the 46 archived stock choices stopped early. The extra
time-ordered searches supply 31 additional budgets.

| Height | Places | Boards | Earlier last budget | First visit at the floor | Root alone at the floor |
|---|---:|---:|---:|---|---|
| 5 | 12 | 116,125,770 | 1 | 114 ticks at 1 mark | 125 ticks at 8 marks |
| 6 | 9 | 73,886,318 | 2 | 245 ticks at 20 marks | 253 ticks at 26 marks |

All 46 choices now reach both counting floors. Among 256 measured
budgets there are 154 triples of finite clean times and 162 of
finite visit times. None shows an increase in the saving. The
232 archived return tables have 447 finite triples, also with
no increase. Of the clean triples, 136 start with a positive
budget at height at least three. At all 206 positive budgets
in that height range the split calculation agrees with the
unrestricted search, including impossible cases. No infinite
cost enters a subtraction.

These are finite search results. The check of the earlier prefixes
and the comparison with the two child clocks use separate records.
On December 17 the search in budget order reproduced all nine
height-five rows at stock 12 and all 27 height-six rows at stock 9
byte for byte, including the counts for each load. The height-six
comparison uses budgets 0 through 26, the first 55 lines of the
longer time-ordered run and the complete budget-ordered run. Both
give SHA-256
`8d751ba5ff52cb59d180a3ec0c4ee7d454897b2d1bba958c0aba783e6d51440b`
for the [same table](extra_clocks/h6_S9.txt). The extra seven budgets
of the longer run are outside this comparison.

[FirstSplit](FirstSplit.v) also bounds what can go wrong with the
hypothesis about the two outer optima. For height at least two, if
B(m) denotes the least time under the split with m marks, then
B(m+1) ≤ C(m) ≤ B(m). The projection proves the first inequality
and assembly the second. This does not give the needed B(m) = C(m)
at every positive m. A shift by one mark matters when taking
differences.

## What to replay

Run these in this directory.

```sh
python3 check_marginal.py
python3 check_marginal.py --search
```

The first command checks the digests of the 278 earlier files, the
old prefixes of the extended tables, finite differences, the two
child clocks separately and all positive-budget clean splits from
height three up. It then compiles the proof and runs coqchk.
The second command also rebuilds the extended rows twice. Allow
several hours for the search by mark budget. The time-ordered search
at height five holds more than 1.9 billion arrows in memory. Run the
two large instances one at a time.

The [original measurements](clocks.md) remain unchanged. The new
tables in `extra_clocks` end when both endpoints have reached
their counting floors. With N sites and S places, every site must
have been placed for a first visit. At least N−S must have been
lifted, and at least N−1 for a clean finish. Once a time reaches
its respective bound, 2N−S or 2N−1, every later saving is zero.
Padding with zero savings cannot produce an increase.
