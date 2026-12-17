# Who can write, and how can readers discover a conflict?

Claim 60d in Chapter 18 asks two questions of the same record. The
examples below support the description of each rule. The classification
by purpose is the author's reading. None establishes that every charge
buys permanence or that somebody relied on the record.

## Work

In [Bitcoin Core v28.0](https://github.com/bitcoin/bitcoin/tree/110183746150428e6385880c79f8c5733b1361ba/src),
`pow.cpp` 137–153 rejects negative, zero, overflowing or excessive targets
and hashes above the target. Equality passes this check. In
`validation.cpp` 3912 and 4167 the header check and the contextual
difficulty check are separate. In `chain.cpp` 131–143 the complement
calculation gives floor(2^256 / (target + 1)). In
`node/blockstorage.cpp` 155–166 and 227 work accumulates and the candidate
ordering compares chain work before breaking ties. In `validation.cpp`
3240–3257 the search starts at the high end of that ordering and checks
the path. Work thus enters both admission of a block and choice between
competing histories. This says nothing about a transaction fee or a
guarantee that a particular block will stay.

## Certificate logs

[RFC 9162 §4.2.1](https://www.rfc-editor.org/rfc/rfc9162.html#section-4.2.1)
(lines 875–901) imposes rejection conditions on submissions including
ordering of certificates. [§11.3](https://www.rfc-editor.org/rfc/rfc9162.html#section-11.3)
(lines 2586–2609) discusses conflicting views, comparison by clients and
the limits of the specification. For one log, two authenticated heads of
equal size with different root hashes expose a contradiction. Different
sizes alone do not. An admission rule cannot make those clients meet.
The two copies of the RFC in the manifest agree byte for byte. They are
two copies of one source.

For a concrete **v1** comparison, [Google's v1.2.2 implementation](https://github.com/google/certificate-transparency-go/tree/6b2be7508011bf6c81c13a9ec532754e77c9bc79/trillian/ctfe)
checks an incoming chain before queueing the leaf (`handlers.go` 466–501,
934–936). See the root pool, path verification and RFC 6962 check in
`cert_checker.go` 139–185. This demonstrates the separation in code.
It cannot establish deployment of v2 or supply the independent monitor
observation required by MONITOR.

## A refundable deposit

Chapter 18 offers this arrangement as a possibility. A concrete analogue
is the archived [Substrate identity pallet](https://github.com/paritytech/substrate/blob/033d4e86cc7eff0066cd376b9375f815761d653c/frame/identity/src/lib.rs#L330-L364).
For a registration without extras beyond its fields, lines 330–364
compute a basic amount plus a per-field amount. Updates reserve the
increase or release the decrease. Clearing the identity releases the
deposit (468–480). Forced removal by the designated authority slashes
the reserve (820–837). A disagreement by itself does not trigger that
action. Holding value while a record stays can ration space even when a
normal removal returns the value. This example adds no system to the
five surveyed in Claim 65 and makes no claim about a running chain.

## Recheck

Run `python research/frame/record_sources/verify.py --online` with GitHub
CLI access to retrieve the nine files at fixed revisions and compare
their complete SHA-256 digests and selected lines with
[the passage record](passages.json). Without the flag the script checks
the saved fragments and runs illustrative boundary cases for the three
rules. The completion register pins the entire record. The cases use
decoded canonical targets and simple deposits with sufficient funds.
They do not execute upstream software or authenticate real log heads.
