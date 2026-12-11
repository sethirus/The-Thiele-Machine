# Pointer Thesis · amendment 2, 11 December 2026

The [registered protocol](protocol.md) and [amendment 1](amendment-1.md) stand. This amendment fixes how the Ethereum case decides whether a priced record is relied on. It is published before any reliance observation.

## Why

Under the registered test a priced write fails only when observers cover every recipient and action. Anyone can read Ethereum storage privately, so that coverage is unattainable there. Every unread write would stay inconclusive, and the second prediction could pass or stay open on Ethereum but never fail. This amendment draws a closed boundary: only actions recorded on the chain count. Readers acting off the chain are not observed. That boundary is chosen. It can miss a real use and so leans toward failure.

## What had been seen when this was written

To find an endpoint that serves traces, block 22,000,000 was fetched with its transaction list, and its first transaction was traced for storage changes; one account's storage changed. Block 21,999,000, outside the sample and the window, was traced to measure cost, and one of its transactions was traced to test a custom tracer. No later read of any sampled record had been examined.

## The sample

The parents are blocks 22,000,000 through 22,000,015, as registered. In each, take the first transaction in block order whose receipt reports success and whose execution runs at least one instruction. A plain transfer to an account without code, or a call to a precompile, runs none and is skipped.

Its priced records are the storage slots it set with SSTORE in a call frame that did not revert. A slot is named by the contract whose storage holds it and its key. The record is the slot's value at the end of the transaction. The registered collector counted SSTORE instructions before rollback; this count keeps only writes that persisted.

## When a record is relied on

A record is relied on when a later transaction does all of the following:

1. It comes later in the same block or in one of the next 7,200 blocks, about a day.
2. Its receipt reports success, and it was sent from an address other than the sender of the writing transaction.
3. In a call frame that does not revert, it executes SLOAD of the slot while the slot still holds the recorded value.
4. The loaded value reaches the condition of a JUMPI in that frame. The value is followed through the stack, by arithmetic, comparison and bit operations, DUP and SWAP.

A value passed through memory, return data, a log or a call is not followed. So the rule can miss a use but never invents one.

## Verdicts

A record passes at the first transaction meeting the rule. It fails when its window closes with none. It is inconclusive only if some block in its window could not be traced after repeated attempts. Those blocks are listed. The second prediction is then scored as amendment 1 sets out: 2a, 2b and 2c from N, k, f and u for the one priced instruction, SSTORE.

## Method

Candidate transactions come from storage-access traces of every block in the windows (geth's prestate tracer without code). A candidate is a later transaction that touched a sampled slot. Each candidate is then decided by a tracer that marks values loaded from sampled slots and reports a JUMPI whose condition carries a mark. Traces come from a public endpoint that serves them; headers and receipts from the registered endpoint. The code and every response used for a verdict are kept under `research/pointer/`.
