# Who used the message?

[Amendment 5](../amendment-5.md) was on work/thesis at
[5bb0c46](https://github.com/sethirus/The-Thiele-Machine/commit/5bb0c46e7f766e09ea88ba36a8b9f0418ffc9ca1)
before the first run on 17 December 2026. These are controlled matches
between two independently written players. The question concerns the
second prediction of 71c. The first and third predictions were not tested.

**All sixteen payments bought a place in the pool. All sixteen messages
reached both sides. None changed an opposing command under either
substitution.** The registered majority prediction failed here after
passing on the fresh Ethereum sample. A teammate may be the intended
reader. Both results depend on who counts as another party and how
reliance is tested.

## Results

Each row counts payments and records equally. The reader is the opposing
team. Numbers after A or B below identify the robot. Match 0 put hades
on A. Match 1 put kryptonite on A. Each submission cost one unit and
entered the block in its submission round. No sampled message was left
pending. Block positions start at one.

| Match | Key | Sender | Block.position | First opponent and round | Opposing deliveries | Other teammate deliveries |
|---|---:|---|---|---|---:|---:|
| 0 | 1 | A0 | 1.2 | B1 in 2 | 12 | 5 |
| 0 | 2 | B1 | 1.3 | A0 in 2 | 6 | 10 |
| 0 | 3 | B1 | 1.1 | A0 in 2 | 6 | 10 |
| 0 | 4 | B1 | 1.4 | A0 in 2 | 6 | 10 |
| 0 | 5 | A0 | 2.1 | B1 in 3 | 7 | 4 |
| 0 | 6 | B10935 | 5.2 | A0 in 6 | 2 | 6 |
| 0 | 7 | B10935 | 5.1 | A0 in 6 | 2 | 6 |
| 0 | 8 | A0 | 7.1 | B1 in 8 | 7 | 1 |
| 1 | 1 | A0 | 1.3 | B1 in 2 | 6 | 10 |
| 1 | 2 | A0 | 1.1 | B1 in 2 | 6 | 10 |
| 1 | 3 | A0 | 1.4 | B1 in 2 | 6 | 10 |
| 1 | 4 | B1 | 1.2 | A0 in 2 | 12 | 5 |
| 1 | 5 | B1 | 2.1 | A0 in 3 | 7 | 4 |
| 1 | 6 | A11132 | 5.1 | B1 in 6 | 2 | 7 |
| 1 | 7 | A11132 | 5.2 | B1 in 6 | 2 | 7 |
| 1 | 8 | B1 | 7.1 | A0 in 8 | 7 | 1 |

| Rule and sample | N = T | k = p | f = q | u = r | 2a every | 2b majority | 2c any | Revised |
|---|---:|---:|---:|---:|---|---|---|---|
| Registered, match 0 | 8 | 0 | 8 | 0 | fail | fail | fail | fail |
| Registered, match 1 | 8 | 0 | 8 | 0 | fail | fail | fail | fail |
| Registered, pooled | 16 | 0 | 16 | 0 | fail | fail | fail | fail |
| Conservative, match 0 | 8 | 0 | 0 | 8 | open | open | open | open |
| Conservative, match 1 | 8 | 0 | 0 | 8 | open | open | open | open |
| Conservative, pooled | 16 | 0 | 0 | 16 | open | open | open | open |

Both controls repeated exactly. Each of 32 trials changed the designated
opponent readings through round 30. All 192 substitutions were observed.
After removing the lines recording the substitutions, every remaining
trace line matched its control. The conservative score leaves every case
open because a different substitution could have mattered. The recorded
actions are commands, including attempts. A response internal to a robot
is outside this test. There is no evidence here about a later round,
other teams, tournament play or the fraction of ordinary messages in use.

## What was observed

The published [rule](https://github.com/battlecode/battlecode20/blob/7618f6be7d12da39f2e6e25801e578f1fecfbd86/specs/specs.md#communication)
precedes the test. The [controller](https://github.com/battlecode/battlecode20/blob/7618f6be7d12da39f2e6e25801e578f1fecfbd86/engine/src/main/battlecode/world/RobotControllerImpl.java#L955-L1017)
checks funds and message size, deducts the bid and copies the payload.
[The world](https://github.com/battlecode/battlecode20/blob/7618f6be7d12da39f2e6e25801e578f1fecfbd86/engine/src/main/battlecode/world/GameWorld.java#L712-L726)
polls the queue and appends the same transaction objects in block order.
The only return of these objects to a player is through the controller's
getBlock. Aggregate resource levels, robot movements and later messages
do not identify the exact submission. No client, network spectator or
replay reader participated. Neutral cows issued moves and never received
a block. A replay sink cannot issue orders.

[Instrumentation](instrument.py) inserts [logging](ReceiptTrace.java)
in a separate engine copy. Players are unchanged. A replacement is made
only in the returned array. Repeated reads get the same replacement
object, retaining its original random priority identifier. The key used
for scoring is the submission number within the match. The controls log
C for a command, P for a paid submission with bid and observed debit,
B for the ordered block, R for the entire reply to a robot and E for
round end. X marks a substituted record immediately after its R.
The archive holds those lines and console output for all 36 runs.

## Repeat the check

From the repository root, the offline replay needs only Python.

```sh
python research/pointer/paid/replay.py
python -m pytest -q tests/test_paid_messages.py
```

A second local run fetched the sources and dependencies again, compiled
both players and the engine from scratch and reproduced all 36 trace
files and console logs byte for byte. The packed archive SHA-256 was
`a8ba05bfe73faf151eff8e75a28904873e5a4903980d710e79fc5178c5eb9d61`
both times. This checks reproducibility on this host. Both runs used the
same instrumentation.

The replay reconstructs the sample, blocks, deliveries and comparisons.
A separate test reconstructs every altered trace directly from control
lines. Mutations test missing data, changed editions, a command from the
wrong side, an actual response and a player fault. This checks the
recorded experiment. Rebuild the public sources to check the collector.

For another run use a clean Linux directory with Git, curl, sha256sum,
Python and Temurin JDK 8u514-b01 for x86-64. The JDK archive used here
has SHA-256 `27eda854481d20806d918b30cdd417c6bed4fd15882e24f3595dc8ae7fb5d095`.
The [source list](fetch.py) uses [four Git commits](instrument.py)
and the engine's Maven dependencies checked against [these sums](jars.sha256).
The JSI snapshot was absent from Maven Central. We built the upstream
JSI sources at fc57cd1b22935532220af02bc547704684eb02bc instead.
Use a disposable environment for third-party code. No network is needed
after fetching. Set JAVA8_HOME to that JDK.

```sh
cd research/pointer/paid
work=$(mktemp -d)
python fetch.py "$work/input"
ln -s "$JAVA8_HOME" "$work/input/jdk"
python instrument.py "$work/input"
python collect.py "$work/input" "$work/trials"
python replay.py --pack "$work/trials" --archive "$work/again.gz" > "$work/again.json"
python replay.py > "$work/original.json"
diff -u "$work/original.json" "$work/again.json"
```
