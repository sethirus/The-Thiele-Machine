# Ethereum fresh sample under amendment 3

[Amendment 3](amendment-3.md) was registered after the [first Ethereum result](results.md). It revised the second claim and registered a fresh sample for it: parents 23,000,000 through 23,000,015, with children through 23,000,016. No block in that range had been fetched or traced when it was written. This file reports that sample. The registered claim and verdict rule are quoted from amendment 3 unchanged. The 211 records of the first sample are not counted here.

The revised claim: *a price on making a record buys its keeping, not its use. A priced record need not be relied on, but most transactions that pay to make records leave at least one that somebody else relies on.*

## What was run, and when

The two collectors used for the first sample were rerun with only the heights changed (new options `--first` and `--suffix`; the defaults still give the registered 22,000,000 sample). Collection ran on 13 December 2026:

* `python research/pointer/collect_ethereum_blocks.py --first 23000000 --suffix _amendment3 --out research/pointer/observations` at 08:07 UTC, taking about ten seconds ([observation](observations/ethereum_blocks_amendment3.json)).
* `python research/pointer/collect_ethereum_reliance.py --first 23000000 --suffix _amendment3 --out research/pointer/observations`, from 08:07:20 to 09:36 UTC, about 1 hour 29 minutes with the default four workers, in one uninterrupted run ([summary](observations/ethereum_reliance_summary_amendment3.json), [every record and verdict](observations/ethereum_reliance_amendment3.json.gz), with the [block](observations/ethereum_reliance_blocks_amendment3.jsonl.gz), [decision](observations/ethereum_reliance_decisions_amendment3.jsonl.gz) and [sample](observations/ethereum_reliance_samples_amendment3.jsonl.gz) traces beside it).

The sample, priced records, reliance rule, 7,200-block window, sender exclusion and tracing method are those of [amendment 2](amendment-2.md), carried out by the same code. Each record's window, from its own block through 7,200 blocks later, was scanned to block 23,007,215. The execution chain's finalized head at collection was block 26,619,951, and the beacon node's finalized epoch was 495,634.

## Endpoints

These were the same public endpoints as the first run, with no API key. All of them answered, and none was refused by the network gateway.

* Registered execution endpoint (headers, block hashes): Ethereum PublicNode, `https://ethereum-rpc.publicnode.com`.
* Second execution endpoint and trace endpoint (cross-check hashes, receipts, `debug_traceTransaction`, `debug_traceBlockByNumber`): dRPC, `https://eth.drpc.org`.
* Consensus-layer node (canonical status, finality, execution payload hash): `https://ethereum-beacon-api.publicnode.com`.

## Departures

* Receipts came from the trace endpoint (dRPC), as in the first run. The registered endpoint returned no receipt for these blocks (`eth_getTransactionReceipt` and `eth_getBlockReceipts` both returned null for block 23,000,000), so it has pruned receipts this old. Each receipt was bound to the registered endpoint's block hash and checked against the trace's own success flag.
* As in the first run, prestate block traces are kept as digests with the candidates they named, not in full. Rerunning the collector reproduces them.
* The first run stopped at a time limit and was resumed from its logs. This run was not interrupted, so it needed no resume. No block or candidate failed to trace, so `--retry-gaps` was not needed.
* The first run also checked that five randomly drawn failed records still held their values at the end of their windows. That check is not part of the registered verdict, and it was not repeated here.

## First prediction

All 16 parents are reported canonical and finalized by the consensus-layer node. Each block hash matches the second execution endpoint and the beacon block's execution payload. In all 16 parent and child pairs, the child names the parent. Its base fee also equals the registered fee rule applied to the parent's gas figures. Seven parents were over the gas target and nine were under it. The rival is present wherever the established event is: bounded support, 16 of 16, with no established parent lacking the rival.

## Per-transaction table

In each parent this is the first transaction, in block order, whose receipt reports success and whose execution runs at least one instruction. At 23,000,003, 23,000,006 and 23,000,008 the transaction at index 0 succeeded but ran no instruction, so it was skipped.

| Parent | Index | Transaction | Instructions | SSTORE executed | Priced records | Passed | Failed | Transaction verdict |
|---|---|---|---|---|---|---|---|---|
| 23,000,000 | 0 | `0x5946ef0de28db53ffe00f0fcdb4cc19c9da234819430bf957cc4c15200d8bcac` | 601 | 2 | 2 | 2 | 0 | pass |
| 23,000,001 | 0 | `0xbab536f74431d4ec1eeb981bd96037d2a97c5ff74be59d37b1c2803e7466de9b` | 10,771 | 16 | 13 | 7 | 6 | pass |
| 23,000,002 | 0 | `0xea464200c062ebdd0c99d3fce09002f1979426ea85f729f5d60a904375a1f44f` | 8,597 | 11 | 9 | 4 | 5 | pass |
| 23,000,003 | 1 | `0xa2582c3445306b468080181fc4b46ad6ff123a0fea08090aa2c6207d25f09e1c` | 498 | 2 | 2 | 0 | 2 | fail |
| 23,000,004 | 0 | `0x981c9eb82e2d7b3a61ad8c4c1573145deb1fc26d2703a069b8ef8b48d1cf1b6c` | 11,247 | 10 | 7 | 4 | 3 | pass |
| 23,000,005 | 0 | `0xe25f7e21a52eb6d96b91b345a96b4f945d40203298d142960334ab232976ab5d` | 45,890 | 32 | 21 | 16 | 5 | pass |
| 23,000,006 | 1 | `0xb6ad8c33d0b2bee24cc1034193cfad2c7a0fe2b3ac06ae7052b4ad1fff6b0b8a` | 344 | 2 | 2 | 1 | 1 | pass |
| 23,000,007 | 0 | `0x8204cd87af2faeeed489a7280b17ecf0db9d5dfcc0f82401ad68928d8dd40690` | 484 | 0 | 0 | | | does not count |
| 23,000,008 | 1 | `0x80e4f689b97257fb56282558b054d5ddb911070abe931adfa00c8912a4ff3bfa` | 4,074 | 10 | 9 | 4 | 5 | pass |
| 23,000,009 | 0 | `0x12cef1a99578c40dd506b907737f2e9b39bbc46fb9b13921b220dbb7685e2737` | 7,358 | 11 | 9 | 6 | 3 | pass |
| 23,000,010 | 0 | `0xcb725fca70c2ccad93f3147e26c1dca914afcea1f068a8f94b5d8cfe314a9f4d` | 484 | 0 | 0 | | | does not count |
| 23,000,011 | 0 | `0x86026cbf99afd27e7177c34533319326f87add4a426ce08605b0e96732702de8` | 8,656 | 11 | 9 | 4 | 5 | pass |
| 23,000,012 | 0 | `0x635b32d6261e6d3e6ec91eca56be07dbc3c7e380a721501c4c26f5ba9f42a4d4` | 7,241 | 13 | 11 | 8 | 3 | pass |
| 23,000,013 | 0 | `0x6ffdb3c4786c2dc79d232516231c390228a6244330aa9278e97e01400ea2bd75` | 7,291 | 11 | 9 | 5 | 4 | pass |
| 23,000,014 | 0 | `0x8ff0e53b22c703b5066bdfe0c0ce328104a18ffaef75840507ce3d81bcb80fd7` | 8,523 | 12 | 10 | 6 | 4 | pass |
| 23,000,015 | 0 | `0x81da0054ddff1bc5889855d53810bb5dc6b24d947b7ad5b6934748771e128b9c` | 13,274 | 7 | 6 | 5 | 1 | pass |

The sampled transactions at 23,000,007 and 23,000,010 each ran 484 instructions and executed no SSTORE. They made no priced record, so under amendment 3 they do not count. The failing transaction at 23,000,003 made two records in contract `0xc4441c2be5d8fa8126822b9929ca0b81ea0de38e`. No later transaction touched one of them. The other was touched once, at block 23,005,694, by a successful transaction from another sender that did not branch on it.

## Counts and verdict

Sixteen transactions were sampled. Fourteen made at least one priced record, so T = 14. Thirteen passed (p = 13), one failed (q = 1) and none was inconclusive (r = 0). No block in any window was left untraced.

2p = 26 > T = 14, so **the revised claim passes** on the fresh sample. Thirteen of the fourteen counting transactions left at least one record that another sender relied on within 7,200 blocks.

## 2a, 2b and 2c on the fresh records

There were 119 priced records (N), from 150 SSTORE instructions executed in frames that did not revert. Of these, 72 passed (k), 47 failed (f) and none was inconclusive (u).

* **2a** (every priced record) **fails**: f = 47 ≥ 1.
* **2b** (a majority in normal use) **passes**: k = 72 > N/2 = 59.5.
* **2c** (reliance at all) **passes**: k ≥ 1.

On the first sample, 2a failed, 2b failed (99 of 211) and 2c passed. Of the 47 records that failed here, 6 were never touched by a later transaction. Another 10 were acted on only by the writing transaction's own sender, and 31 were read or written later without reaching a branch. Of the 72 records that passed, 35 were relied on later in the same block. The median delay was one block and the longest was 664 blocks.

The same bound as amendment 2 applies. Only actions recorded on the chain count, and a value passed through memory, return data, a log or a call is not followed. The rule can therefore miss a use, but it never invents one.
