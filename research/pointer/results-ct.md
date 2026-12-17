# Certificate Transparency sample under the registered protocol

The [registered protocol](protocol.md) of 9 December 2026 fixed the Certificate Transparency case. On 9 December the network gateway refused Google's signed log list, and later the candidate log's signed tree head, so [results.md](results.md) left the case inconclusive. This file reports a second collection under the same protocol, with nothing in it changed. The registered wording is quoted below unchanged.

> Select the first usable RFC 6962 v1 log in lexicographic log-ID order from Google's signed log list v3 whose temporal interval contains 2026-12-09 and whose state is usable. Record the list version, signature verification, selected log and tree head. Choose leaf index zero. Verify its inclusion path to that signed head. Compare the result with a leaf-only reader and the rival event that an independent monitor actually acted on this entry. A verified inclusion is direct evidence about the tree; a fetched path on our workstation is our own inspection. Attribute an independent monitor action only to an independently published artifact tied to the same entry and head. An inaccessible list, missing signature, missing proof or unobserved monitor leaves the affected verdict inconclusive. No per-entry fee is stipulated by this protocol.

## What was run, and when

Collection ran on 13 December 2026, from 09:47:48 to 09:51:07 UTC.

* The list, its detached signature and the signing key were fetched at 09:47:48–09:47:49 UTC. The signature was checked with `openssl dgst -sha256 -verify`.
* `python research/pointer/collect_network.py ct --trusted-pem research/pointer/observations/ct_log_list_pubkey.pem` ran from 09:48:11 to 09:48:13 UTC and exited 0. This is the collector already in the repository, unchanged. It verifies the list signature, selects the log, checks that the log ID is the SHA-256 of the log's key, verifies the tree head signature, fetches leaf zero and its audit path, and checks the path against the signed root.
* The leaf with its `extra_data`, the signed tree head and the independent monitor's pages were fetched separately from 09:48:04 to 09:51:07 UTC.

Every response used for a verdict is kept: [record](observations/ct.json), [list v100.2](observations/ct_log_list_v100.2.json.gz), [signature](observations/ct_log_list_v100.2.sig), [key](observations/ct_log_list_pubkey.pem), [crt.sh certificate page](observations/ct_crtsh_13244925866.html.gz) and [crt.sh monitored logs](observations/ct_crtsh_monitored_logs.html.gz). `tests/test_research_handoffs.py::test_recorded_ct_verdict_matches_its_observations` repeats the selection, the signature checks and the inclusion check from these files, and checks the verdicts against the registered rule.

## Endpoints

No request was refused by the network gateway except the GitHub API requests noted below.

* `https://www.gstatic.com/ct/log_list/v3/log_list.json`: 200, 69,836 bytes, `Last-Modified: Sat, 12 Dec 2026 14:28:00 GMT`.
* `https://www.gstatic.com/ct/log_list/v3/log_list.sig`: 200, 512 bytes.
* `https://www.gstatic.com/ct/log_list/v3/log_list_pubkey.pem`: 200. Byte-identical to the key Mozilla distributes (next item).
* `https://raw.githubusercontent.com/mozilla-firefox/firefox/629a232735487edaa49482d84806f83827cf8010/security/manager/tools/log_list_pubkey.pem`: 200. This is the trusted key, the same one [results.md](results.md) used for the archived list.
* `https://ct2026-b.trustasia.com/log2026b/ct/v1/get-sth`: 200, at 09:48:04 and 09:48:39 UTC. Both gave the same head.
* `…/ct/v1/get-entries?start=0&end=0`: 200 inside the collector. A separate request at 09:48:37 UTC got 429 from the log server, a rate limit and not a gateway refusal. It was repeated once at 09:50:39 UTC and got 200, with the same `leaf_input` as the collector's.
* `…/ct/v1/get-proof-by-hash`: 200 inside the collector.
* `https://crt.sh/?q=yb809jxvmy.ct-test.ssl.pub&output=json`, `https://crt.sh/?id=13244925866` and `https://crt.sh/monitored-logs`: 200.
* `https://api.certspotter.com/v1/issuances?domain=yb809jxvmy.ct-test.ssl.pub…`: 200 with an empty list.
* GitHub REST API, commit history of `crtsh/ctloglists` and `Knight1/CTLogs`, requested to find the list edition in force on 9 December: 403 from the session's GitHub gateway (repository access not enabled). Not retried.

## The list and the selected log

Google's list v3 version **100.2**, `log_list_timestamp` 2026-12-12T13:34:36Z, SHA-256 `d42a95e6767123933a4f6f28cecfdb299eb0d65d1fa914720a6f55b05d8be9a6`. Its detached RSA signature verifies with the trusted key.

Seven RFC 6962 logs (in the list's `logs`, not `tiled_logs`) are usable and have a temporal interval containing 2026-12-09. The smallest log ID is `Jbfv3qETAZPtkweXcKoyKiZiDeNayKp8dRl94LGp4GU=`, **TrustAsia log2026b**, `https://ct2026-b.trustasia.com/log2026b/`, usable since 2024-09-20 and with interval 2025-12-24 to 2027-01-08. The same log comes first whether the IDs are ordered as text or as decoded bytes. These are the same seven candidates, and the same selection, that results.md found in the archived list v99.2 of 5 December. The four in-interval logs that are not usable in v100.2 became read-only or retired, by the list's own state timestamps, on 2026-11-13, 2025-09-18 and 2026-02-28. All of these dates are before 9 December.

## Tree head and leaf zero

Signed tree head: size 3,117,741,433, timestamp 1797155217144 (2026-12-13T09:46:57.144Z), root `h1ZsQc5WwNo4RH0TiK6y7HSAvhpJkIVckh1BB+i2FkY=`. Its ECDSA signature verifies with the key in the list, whose SHA-256 is the log ID.

Leaf zero is a precertificate entry logged at 2024-04-30T07:50:13.463Z. It was issued by `TrustAsia DV TLS ECC Test CA G4` for `yb809jxvmy.ct-test.ssl.pub`, serial `1390123ea38c59cdb5f638a6171a1314645767a2`, valid 2026-04-29 to 2026-06-29. The precertificate in `extra_data` has SHA-256 `4ddadaf8…829be2fa`. The 32-hash audit path from the leaf hash reaches the signed root. **Inclusion of leaf zero in the signed head is verified.** As the protocol says, this is our own inspection of the tree, made on our workstation.

## Independent monitor

crt.sh is operated by Sectigo, not by the log's operator. Its certificate page 13244925866 names the same precertificate (SHA-256 `4DDADAF8…829BE2FA`) and lists it as **entry #0 of `https://ct2026-b.trustasia.com/log2026b`**, timestamp 2024-04-30 07:50:13 UTC. It also lists entry #0 of log2026a. crt.sh has indexed the entry under its identity, serial and issuer, and records an attempted revocation check on 2026-10-14 at 22:18:30 UTC. The connection was reset. The page reports the status as unknown. That artifact is tied to the same entry.

The [offline replay](replay_observations.py) checks both archived pages.
The inclusion path covers the leaf. The precertificate in the extra data
needs another check. For this entry its final extension is the 21-byte
poison extension. Removing it and reducing the three enclosing DER
lengths gives the 772 bytes of the certificate body in the leaf, exactly.
The fingerprint of the whole precertificate matches the monitor page.
This is a check of the recorded specimen, with no general certificate
validation claim.

It is not tied to the same head. For this log, crt.sh publishes its latest tree head as 2026-10-14 23:02:22 UTC with tree size 3,004,320,509, last polled at 2026-10-14 23:05:49 UTC. It publishes no root hash. That head is not the one verified above, and with no root no consistency proof could tie the two. Cert Spotter's public issuances API returned nothing for the leaf's name. No other independent artifact naming this entry and this head was found.

## Departures

* Collection was on 13 December, not 9 December. The 9 December attempts are reported in results.md. The protocol fixes the date that the log's interval must contain, not the date of collection.
* The list used is the edition served on 13 December (v100.2, timestamp 12 December), not one in force on 9 December. The protocol names no edition date. An edition in force on 9 December was sought through the GitHub API of two list archives, which the gateway refused. Both the 5 December edition (v99.2, results.md) and the 12 December edition select the same log, and every state change of an in-interval log recorded in v100.2 predates 9 December. An intermediate edition selecting a different log cannot be excluded from these two editions alone.
* The signed tree head is the head served on 13 December. The protocol fixes none. Leaf zero is in every later head that is consistent with this one, but no consistency proof was fetched, and none is claimed.
* The protocol names `google/certificate-transparency-go` v1.3.0 as the reference implementation. It was not run. The verification used the repository's standard-library collector, which implements the RFC 6962 tree head signature and the audit path for leaf zero. The test above checks the path again with the general RFC 9162 algorithm.
* One request to the log was rate-limited (429) and repeated once after two minutes. This was the log server's own limit, not a refusal by the gateway.

## Verdicts under the registered rule

1. **Established event and passing rival: inconclusive.** The established event, inclusion of leaf zero in the signed head, passes: the list signature, the head signature and the audit path all verify. The rival is that an independent monitor actually acted on this entry. The only independent artifact found (crt.sh) is tied to the entry but not to the head. The protocol attributes a monitor action only to an artifact tied to both, so the rival is unattributed, and the protocol makes an unobserved monitor inconclusive. Not finding such an artifact is not evidence that no monitor acted, so this is not a counterexample.
2. **Priced events: empty sample.** No per-entry fee is stipulated (N = 0).
3. **Can this reader recover the event?** A reader holding leaf zero, its 32-hash audit path, the signed head and the log's key recovers inclusion on this observed run. A leaf-only reader holding the 821-byte `leaf_input` does not. The same bytes fit a run in which they were logged and a run in which the log signed a head over other leaves. That pair is a construction, not two observed production runs.

So the Certificate Transparency case moves from "list, head, inclusion and monitor unconfirmed" to: list, head and inclusion confirmed, monitor action tied to the entry but not to the head. **The first verdict remains inconclusive**, and the reason now lies only in the monitor clause.
