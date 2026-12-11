# Pointer Thesis · amendment 3, 11 December 2026

The [registered protocol](protocol.md) and amendments [1](amendment-1.md) and [2](amendment-2.md) stand, and so do their results. This amendment is written **after** the Ethereum result. It states a revised second claim and registers a fresh sample to test it. The 211 records already scored are not evidence for the revision.

## What the result was

Under amendment 2, on the registered sample (parents 22,000,000 through 22,000,015), the first prediction held in all sixteen parent and child pairs. Of 211 priced records, 99 were relied on by another sender within 7,200 blocks and 112 were not: 2a and 2b failed, 2c passed. Of the 112, 70 were never touched by a later transaction, 24 were acted on only by the writing transaction's own sender, and 18 were read or written later without reaching a branch. Eleven of the sixteen sampled transactions left at least one record another sender relied on. [Summary](observations/ethereum_reliance_summary.json) · [Results](results.md)

## The revised claim

The first claim is unchanged. The second becomes: *a price on making a record buys its keeping, not its use. A priced record need not be relied on, but most transactions that pay to make records leave at least one that somebody else relies on.*

The per-transaction form was chosen after seeing that eleven of sixteen transactions met it. That is why it is tested only on the fresh sample below. The weaker form (the priced instruction carries some relied-on record at all, reading 2c) is not adopted: almost any sample passes it.

## The fresh sample

No block in this range had been fetched or traced when this was written.

* Parents: blocks 23,000,000 through 23,000,015, with children through 23,000,016.
* In each, the first transaction in block order whose receipt reports success and whose execution runs at least one instruction, as in amendment 2.
* Its priced records, the reliance rule, the 7,200-block window, the sender exclusion and the tracing method are exactly those of amendment 2. The same collectors are used with the heights changed.
* The first prediction is checked as before: finality from a consensus-layer node and the base-fee rival for each parent and child pair.

## Verdict

A sampled transaction *counts* if it made at least one priced record. Among the counting transactions (T of them), a transaction *passes* when one of its records passes, *fails* when all its records fail, and is *inconclusive* otherwise. With p passing, q failing and r inconclusive transactions:

* the revised claim **passes** if 2p > T;
* it **fails** if 2(p + r) ≤ T;
* otherwise it is **inconclusive**, and the untraced blocks are listed.

Report 2a, 2b and 2c on the fresh records as well, for comparison with the first sample.
