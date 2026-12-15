# Two readers at the same counter

## Plan recorded before the first measurement

Chapter 18 asks what a write fee, a bond and a barrier do about two people
being given incompatible pages. Use one real local SQLite store per trial.
The customer wants a durable receipt from each reader. A duplicate value
sent to a different reader is a separate service. A receipt cannot be
withdrawn. One writer controls both requests. Readers can compare at the end.

Compare three policies under the same requests. Each successful write
commits one receipt in its own transaction. Start each batch with a fresh
purse and no receipts. Each reader gets at most one request per page.

* **Fee.** Debit one credit on acceptance. Refuse if there is no credit.
* **Bond.** Reserve one credit on acceptance. Refuse if there is no
  available credit. After all requests, compare both readers, forfeit both
  deposits on each conflicting page and release all other deposits.
* **Barrier.** Accept only when the page is new or the previous value
  matches. No debit. The two readers share the same transactional check.

Use WAL with synchronous FULL, one connection, a common schema and index,
and no concurrency. Generate 64 numbered pages. Reader A receives the page
number as its value, B the same number except on the first 0, 4 or 32 pages,
where B receives its negative. Number from 1. Shuffle all 128 requests with
Python Random(seed).shuffle for seeds 0 through 11. Cross each seed and
conflict count with 96 and 128 starting credits. Use the six permutations of
fee, bond, barrier in that order, lexicographically by positions 0,1,2,
cycling by seed. No adaptive stopping, exclusions, warmup or retries of
individual trials. If validation fails, identify the flaw before a full rerun.

## Outcomes and decision rule

Acceptance means a committed receipt, confirmed on reopening the database.
A contradiction is a page with two different accepted values. Count those
pages even if the writer later loses money. Record every request, verdict
and elapsed time through commit or refusal in nanoseconds. Use the nearest
rank 95th percentile of accepted delays in each trial. Measure process CPU
time around the whole stream including refusals, final comparison and
settlement, excluding setup and the independent readback. Divide by accepted
receipts. Record settlement elapsed time separately, peak reserved capital,
credits lost and ending balance. Credits are artificial and cannot be
converted to processor time.

For each budget and conflict count report medians across the twelve trials,
with minimum and maximum for timing variation. Report every contradiction,
even if the median is zero. Disqualify a policy in that condition if any
trial has a contradiction. Among survivors maximize total accepted receipts,
then minimize median CPU per acceptance, then median accepted p95. Report
ties. If timing alone decides, repeat the ranking leaving out each seed once
and flag unstable results. Check that the unpriced barrier never admits a
conflict and that the paid policies agree on admissions when they reserve or
spend identical amounts. Treat violations as implementation errors.

No inference about deterrence, network consensus, power loss, real currency,
or universal speed follows from this workload. Every policy sees the same
attempts, including attempted contradictions, regardless of incentives.
