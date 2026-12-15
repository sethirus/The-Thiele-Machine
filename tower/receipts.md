# Release the edition that passed

A caller can submit the words “this list is sorted.” The service accepts a list of integers, compares each neighbor itself, and issues a random 256-bit receipt only when that check succeeds. Its SQLite transaction binds the token to the object, edition, complete value and installed checker version. Another transaction releases exactly that recorded value only if the requested edition is still current. Reading an earlier successful check remains useful after an edit. Releasing it as today's edition requires a new check.

Try the complete client and server together from the repository root:

```sh
python tower/examples/receipt_trials.py
```

For an application, start `python tower/receipt_service.py --db /private/authority.sqlite --socket /run/thiele/check.sock`. Give the authority its own operating-system account, a private database directory, and ownership of the service code and socket directory. Give the agent group permission to traverse the socket directory and connect to its group-owned mode-0660 socket without directory write access. The server sets a private creation mask. Run the client under a different account. Each client allowed to connect may edit the service's example objects. This service implements edition integrity for one claim. Separate ownership or authorization for individual callers requires a policy at that boundary.

The Python binding is `tower.receipt_service.call`. Call create with a name, value and policy. A finite policy also takes a positive editions budget and refuses writes on exhaustion. The invalidate policy drops cached results with one scheduled merge charge per write. The value policy keys reuse on the complete canonical list and the installed check. Its response names the edition originally checked. All updates name the expected edition. A successful check returns a bearer token. The example integration combines check and publish and uses the exact value returned from publication. The publication decision and the protected release record share one transaction. An external consumer with its own independent mutable state needs its own atomic handoff. [Python integration](examples/checked_agent.py)

Across 25 independent fixture objects, both the self-reported status and the digest-checked archived status accepted four invalid current claims on every trial. The service rejected all four each time. All three accepted the genuine case. Reusing an answer on identical data passed while the service still identified its earlier edition. Every trial also exercised an exhausted finite budget and invalidation. The timing fields report a whole fixture and medians of 100 valid calls per consumer, including local socket and SQLite costs for the service and in-memory work for the other two. They measure this host and these three consumers. [Trial data](examples/receipt_trials.json) · [Replay](examples/receipt_trials.py)

The restored snapshot in the fixture belongs to the client. Receipts depend on a trusted checker, a surviving authority database and a consumer which requires publication. Rolling that database and all its witnesses back together requires an independently surviving freshness record for detection.

## Which copy survived?

Run `python -m pytest -q --require-passes tests/test_service_delivery.py` to reproduce Chapter 16's 25 trials and the restart checks. The test compares every decision count with both the printed claim and the stored fixture. Timings depend on the host.

The service compares adjacent integers in a list. Its claim is exactly `integers-in-nondecreasing-order/v1`. Publication means committing the checked list to the database. A ticket says nothing about an external deployment or a different checker.

Save a copy of the authority after the first successful check. Edit the list and restart the live authority. It refuses the old ticket. Put the numbers back. It can reuse the answer about those numbers and still tell you which edition passed. Checking the new edition gives a different ticket. Retrying publication after a restart leaves one publication for that ticket. The finite edition limit, cache invalidations and charge count also survive a restart. A rejected write leaves the previous cache entry and charge count intact.

Now run a separate authority on the earlier copy. That one accepts the original ticket and has never seen the new one. This is the limit in the last question at the third desk. The caller's clock can be wrong. If the authority's entire history is also replaced, detecting the replacement requires evidence outside that history.
