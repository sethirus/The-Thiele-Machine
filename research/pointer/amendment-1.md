# Pointer Thesis · amendment 1, 11 December 2026

The [registered protocol](protocol.md) stays as frozen at f49b779. This amendment is published separately, as that protocol requires. It states the scope of the first prediction and adds a second reading of the second prediction. The original wording stays on record in the protocol and in the edition that preceded this one.

## What had been observed when this was written

No Ethereum header, receipt or transaction trace had been retrieved. The Certificate Transparency leaf, its signed tree head and its inclusion path were unconfirmed. The Git and SQLite samples had been collected, and neither contains a priced event. So no observation bearing on the second prediction existed. The Git and SQLite verdicts on the first prediction already compared events about one edition. This amendment leaves them as recorded.

## Amendment A: the first prediction compares events about one object and edition

As first stated, the first prediction compared the established record with every passing event in the whole system. Take any system that keeps two independent records, relied on by different readers. Where the first record is established and the second is still open, the second record's passing event is absent. So the first prediction failed for nearly every real system, whatever its readers did. The registered cases never tested that form. Each compares rivals on the same object and edition.

The first prediction now reads: hold one object and edition fixed, and the readers the test names. Wherever the established record for that object and edition holds on a reachable run, every other event about the same object and edition that passes the test for those readers holds too.

The scope is the object, its edition and the readers. It is not narrowed to one claim. The registered Ethereum rival is use of a parent block's gas figures to obtain the child's next base fee. That is a different claim about the same block than inclusion of a receipt in it. The registered Git rival is that a hosted job ran on the edition. That is a different claim than the commit's existence. Restricting rivals to the same claim would define both away.

The established record is still found from the system's checking and writing rules alone, as Chapter 19 requires. If those rules produce one mark combining several checks, such as a gate requiring all of them, that mark is the established record. Choosing a combination because the readers turn out to rely on it is not allowed.

## Amendment B: the second prediction is scored in three readings

For each record-making instruction the system prices, count its sampled records. Let N be their number, k the number that pass the reliance test, f the number that fail it under complete recipient and action coverage, and u the number left inconclusive, so that k + f + u = N. Report all four numbers with every verdict.

**2a, unchanged: every priced record.** 2a passes when k = N. One failure (f ≥ 1) refutes it. Otherwise it is inconclusive.

**2b, added: in normal use.** The model prices instructions, not single invocations, so this reading matches it: the records a priced instruction makes are, in normal use, relied on by parties who did not make them. 2b passes when k > N/2. It fails when k + u ≤ N/2, since then a majority is out of reach even if every inconclusive record passed. Otherwise it is inconclusive.

**2c, added: the instruction carries reliance at all.** 2c passes when k ≥ 1 and fails when f = N. It is a check that the instruction carries reliance at all, not evidence for the thesis. With N = 16 records of which only one in ten is relied on, at least one passes with probability 1 − 0.9¹⁶, about 81 percent. With 500 records of which only one in a hundred is relied on, the probability is about 99 percent.

The three readings differ in strength. 2a is lost to a single unused write: with 500 records each relied on with probability 0.99, all pass with probability about 0.66 percent. 2b can be won or lost on the registered sample. 2c can rarely be lost. The registered Ethereum sample takes the successful SSTORE instructions in the first successful contract transaction of each parent block, so its fractions describe that sample, not every write on the chain.
