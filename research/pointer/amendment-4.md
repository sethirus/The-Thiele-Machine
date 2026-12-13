# Pointer Thesis · amendment 4, 13 December 2026

**Status: registered by the commit that adds this file.** Nothing has been collected under it.

The [registered protocol](protocol.md), amendments [1](amendment-1.md), [2](amendment-2.md) and [3](amendment-3.md), and their results stand. This amendment asks whether the second prediction can be given a sample outside Ethereum on which it could genuinely fail. The candidates are closed systems where every reader is observed.

## What had been observed when this was written

The registered Git and SQLite samples had been collected. Neither contains a priced event, so both are empty for the second prediction ([results](results.md)). The Ethereum samples of amendments 2 and 3 had been scored ([first](results.md), [fresh](results-amendment-3.md)). The Certificate Transparency sample had been collected again ([results](results-ct.md)). It has no priced event either. No observation of any system was made for this amendment.

## What a failure needs

Under the protocol, a priced record fails only when it is unused under *complete recipient and action coverage*. Missing observers give an inconclusive result. So a sample can fail only when both of these hold:

1. **A priced record.** The system's own rules post an explicit fee when the record is made. This is the sense used in the results and in Chapter 18's table: a fee at write, fixed before looking. A wall (a limit that makes a write unavailable) is not a price. Neither is a cost nobody bills, such as the time or disk a write takes.
2. **Observable readers.** Every channel by which another party can obtain the record is observed, together with the party, the exact edition it obtained and the action it took.

Without the first, the sample is empty. Without the second, every unread record stays inconclusive and the prediction cannot fail.

## Git

**Price.** Git's rules for making a blob, tree, commit or reference charge nothing. The protocol records this ("There is no stipulated per-commit charge in Git"). A hosting service may bill for storage, large files or job minutes, and may cap repository size. Those are the host's commercial terms on keeping or running, or walls. They are not record-making rules of Git. Adopting a host's bill as Git's price would change the system under test, so it is not done here.

**Readers.** No real Git host found exposes who fetched which object and what they then did. GitHub's traffic report gives a repository's maintainers daily counts of clones and unique cloners for fourteen days. It gives no identities, no editions and no actions. A self-run server can log every fetch, including the object IDs requested, so fetches *from that server* can be observed. But checkout, and every action after it, happens on the reader's own machine. Any clone can also be copied onward without contacting the server again. The only arrangement in which every reader is observed is one in which every reader is a logged job run by the operator, such as the operator's own CI. Those readers are not independent parties.

**Conclusion.** No Git sample is registered. With no priced record, any Git sample is empty by construction. The second prediction is vacuous for Git: Git can neither support it nor refute it.

## SQLite

**Price.** SQLite's write path and file format post no charge for making a row, a page or a commit. Its limits (a maximum page count, the compile-time and run-time limits, a full disk) are walls. Some hosted services that run SQLite bill per row written under their own terms. That price belongs to the service, not to SQLite's rules. Adopting it would test the service instead, and that service's readers are its customer's own code. An experimenter who charged a fee for the writes in a controlled run would be inventing a price. Neither is registered.

**Readers.** In the registered two-process experiment every reader is observed, because the experimenter runs every process. So complete coverage is attainable there. But no reader is an independent party, and nothing is priced.

**Conclusion.** No SQLite sample is registered. The second prediction is vacuous for SQLite.

## The systems in Chapter 18's list

Chapter 18's table selects one event in each of five systems.

* **Casper finality.** No fee at write. The stake is a bond, forfeited only for conflicting votes. It is not charged for making the attestation. Attestations travel peer to peer, so any node can receive one and act on it privately. Whether a bond counts as a price is not decided here; a reading that counted it would need its own registration before any data.
* **Gas (SSTORE).** Priced: 20,000 gas for a fresh slot. The readers are not fully observable. Any node can read state privately, and off-chain readers leave no trace on the chain. Amendment 2 made the prediction failable by *choosing* a closed boundary: only actions recorded on the chain count. That boundary can miss real uses, so it leans toward failure. Under it the prediction did fail (2a and 2b on the first sample). That failability comes from the chosen boundary, not from full observation. Other priced Ethereum records, such as event logs, have no on-chain readers at all, since a contract cannot read a log. That boundary would fail every one of them by construction, so it gives no test for them.
* **Attestation.** No price on the quoted registers.
* **Certificate Transparency.** No per-entry fee ([protocol](protocol.md), [results](results-ct.md)). Monitors, auditors and browsers obtain entries without leaving an observable trace.
* **Proof-carrying code.** No price required.

## What this amendment registers

1. **No new sample.** Nothing is to be collected under this amendment.
2. **The finding.** No closed system in Chapter 18's list, and neither Git nor SQLite, both prices record-making under its own rules and has fully observable readers. Ethereum storage is the only priced case. Its second prediction can fail only under the closed boundary chosen in amendment 2.
3. **Vacuous cases are not support.** For Git, SQLite, Casper finality, attestation, Certificate Transparency and proof-carrying code, the second prediction has an empty sample. Report it as "no priced record", never as "no failures" or as support.
4. **Conditions on any later closed-system sample.** These are fixed now, so they cannot be fitted to data. A later amendment may register such a sample only if all of the following are fixed before collection:
   * (a) The price is an explicit fee that the system's own published rules post at record creation. A host's bill, a wall, or a fee introduced by the experimenter does not count.
   * (b) Every channel through which a party other than the maker can obtain the record is named. Each is logged with the party, the exact edition obtained and the action taken. If any channel cannot be logged, the system is ineligible; its records are not merely inconclusive.
   * (c) Reliance is counted only for parties other than the maker, as in amendment 2's sender exclusion.
   * (d) The observation window is fixed.

   Scoring follows amendment 3. The unit is one paid act of record-making (one payment, which may make several records). Each record passes, fails or is inconclusive under the registered reliance test. A unit *counts* if it made at least one priced record. Among the T counting units, a unit passes when one of its records passes, fails when all of its records fail, and is inconclusive otherwise. With p passing, q failing and r inconclusive units, the claim **passes** if 2p > T and **fails** if 2(p + r) ≤ T. Otherwise it is **inconclusive**, and the unobserved gaps are listed. Report 2a, 2b and 2c on the records as well. Under (a)–(d), 2(p + r) ≤ T is a failure of the revised second claim, and any f ≥ 1 is a failure of 2a.

If no system meets (a) and (b), the second prediction stays untested outside Ethereum's chosen boundary. Any statement of it should say so.
