# What Chapter 19 tested

Run `python research/pointer/replay_observations.py` from the repository root
with Python 3.12 and OpenSSL. This is an offline replay from the saved
observations. It reconstructs both counts without calling the original
scoring functions. It also verifies both signatures and the inclusion path
for the certificate log.

## What changed between the two questions?

[The original protocol](protocol.md) and amendments [1](amendment-1.md)
and [2](amendment-2.md) define the unit, window and reader. The dated Git
history records the protocol at f49b779, amendment 1 at 841414a and
amendment 2 at ebc730a, before the first results at 5234f32 and 2878de3.
The feasibility check described in amendment 2 already saw the first
transaction's storage changes. It had yet to inspect subsequent reliance.
[Amendment 3](amendment-3.md) at 1426600 followed the original failure.
Its fresh [results](results-amendment-3.md) are at 6508671.

| Parents, inclusive | Parent comparisons | Passed writes | Transactions with a passing write | Transactions excluded for zero records |
|---|---:|---:|---:|---:|
| 22,000,000–22,000,015 | 16/16 | 99/211 | 11/16 | 0 |
| 23,000,000–23,000,015 | 16/16 | 72/119 | 13/14 | 2 |

In both samples the first prediction survived the parent comparisons.
Each parent was reported finalized and the child used its gas figures.
That checks the implication on these pairs. A finalized parent without
the required rival would break it. This sample cannot establish it for
all reachable states or all readers.

For 71 and spec:pointer-thesis the first 112 misses break the prediction
about **every write**. Even a majority fails, since twice 99 is only 198.
Some reliance was observed. Of the misses, 70 slots went untouched,
24 were acted on only by the same sender and 18 were touched without an
observed branch. We chose the new question after seeing 11/16. That number
cannot count in its favor.

For 71c and spec:pointer-revised, the new question asks whether **more
than half the eligible transactions** left at least one passing record.
Transactions in blocks 23,000,007 and 23,000,010 left no priced record.
Twice 13 exceeds 14, so the fresh sample passes. A tie would have failed.
In that sample 6 slots went untouched, 10 had only same-sender use and 31
were touched without a branch. No unresolved window enters either count.
The fresh sample also fails the old universal prediction.

The archive contains the collector's sample traces, block candidate lists,
and watched-slot decisions. The replay collapses repeated writes in a
transaction to the final slot value, follows each slot through the
7,200-block window and checks the trace digest, sender, outcome and
branch decision. It compares each reconstructed record with the saved
one. The traces do not provide the original nodes, full prestate of
all blocks or identities of private readers. A different address is a
proxy for a different party. The tracer misses some transfers through
memory and calls. PRICE remains a separate test on another system.

## Checking the citation for 69b

Vitalik Buterin, Eric Conner, Rick Dudley, Matthew Slipper, Ian Norden
and Abdelhamid Bakhta, *Fee market change for ETH 1.0 chain*, EIP-1559,
created April 13, 2019. Checked the final specification at
[ba6c342, lines 154–195](https://github.com/ethereum/EIPs/blob/ba6c342c23164072adb500c3136e3ae6eabff306/EIPS/eip-1559.md#L154-L195)
(October 4, 2023). The file SHA-256 is
`4460ad966a22d8501e12d75165c2c784c61748d8128229f115ebac1bfccac59f`.

The ordinary update takes half the parent limit as target and divides
the proportional change by eight. For nonnegative integers, dividing
by the target with remainder and then dividing the quotient by eight
gives the same integer as dividing once by eight times the target.
The combined remainder is at most seven targets plus one target minus
one. Only the increase has a minimum of one. This yields 900, 800 and
700 from 800 and 81 versus 80 for one unit either side of target 100
from 80. Validation compares the result with the child header. The
activation block has its own rule. Treating this mutable field as a
rival is the author's interpretation.

## The controls

Re-running [the Git selector](replay_git.py) retrieved the same revision,
native object hash and skipped job as [the observation](observations/git.json).
A selected revision alone cannot establish that a check ran. The SQLite
CLI built from 189e44dfecdc7868bb860dfb5d98eab371318c37 reproduced
[all six readings](observations/sqlite.json) with [the process test](replay_sqlite.py).
The offline test repeats the visibility sequence on separate local
connections. The old reader saw zero across the commit. A new reader saw
one through the attempted change to two, rollback and reopen.

The [certificate observation](results-ct.md) verifies inclusion in a
tree of 3,117,741,433 entries. The monitor's published head had
3,004,320,509. This cannot link the independent action to the selected
head. MONITOR stays inconclusive. All three controls have an empty
fee sample under the protocol. None supplies a passing priced write.
