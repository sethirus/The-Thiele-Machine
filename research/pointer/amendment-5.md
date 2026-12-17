# A fee for sending a message · 17 December 2026

This registers a controlled test of the second prediction under
[amendment 4](amendment-4.md). At registration I have inspected rules,
imports, reader code and the engine and compiled the players and engine.
I have run no matches and observed no messages. No tournament outcomes
will be inferred. The earlier registrations and results stand.

## Who pays and who can read

Use the published [Battlecode 2020 rules](https://github.com/battlecode/battlecode20/blob/7618f6be7d12da39f2e6e25801e578f1fecfbd86/specs/specs.md#communication)
and that exact engine revision. Each successful `submitTransaction`
deducts a positive bid from team resources and creates one immutable
seven-integer message in the pool. The seven highest priority entries
available at round close enter the block. Inclusion costs nothing further.
Count every sampled submission, including any still waiting at the deadline.

The team pays and controls its robots. Only the opposing team counts
as another party. This is a demanding test for a messaging system whose
users may actively try to conceal their messages from opponents. Also
report how many records other robots on the paying team receive. Those
copies cannot change the verdict.

Use headless local runs with no streaming, spectator, external client,
human intervention or playback. The two independently written players
operate through the game's robot interface. The pool, accounting,
publication and write-only replay and trace sinks are infrastructure.
The only delivery of an exact edition to a player is a successful
`getBlock`. Log both sides, including empty replies, round and robot,
all submissions with cost and payload, queue departures in block order,
and all issued gameplay commands and arguments. Use object identity
and submission order within each match as the edition key. Equal contents
or a repeated random priority key do not identify a submission.
If there is an unlogged delivery channel, reject the system as ineligible.

## Fixed sample

Use the first bundled map in lexical order, `ALandDivided`, with its
supplied seed. Team A runs `mvpatel2000/Battlecode2020`, package
`hades` at `554943ef8a5baaec6b1c16b7c646d010d1555ba6`.
Team B runs `rzhan11/Battlecode2020`, package `kryptonite` at
`3cc4b50d41b663b05ce81d45c513b0b3564b36ca`. Reverse the sides for
the second match. No player edits. Take the first eight successful
submissions in engine order during rounds 1–12 of each match, or all if
fewer. Observe through round 30 inclusive. Do not replace a missing
match, an early ending, a crash or an empty sample. Require two identical
complete control traces per match. An incomplete or unstable control
prevents a pooled verdict.

## Which action depended on it

The job is to choose game commands. Count issued movements, builds,
mining, deposits, digging, pickup, drop, shooting, disintegration,
resignation and submissions, even rejected attempts. Exclude sensing,
debug displays and automatic game updates. For each edition received
by the opponent run two separate interventions from the same start.
On every opposing read of just that edition, substitute

1. seven zeros for its message, or seven ones if already zero, or
2. the next larger fee, or one less at the maximum signed integer.

Keep actual payment, priority key, block, position and all other fields
unchanged at substitution. These are probes of the reader, not legal
alternative bids. Require an identical trace up to first delivery.
Compare the sequence of opposing commands by round, robot, name and
arguments. A pass needs an actual command after receipt that differs
or disappears under either probe. Report the first differing command
and the read that preceded it. A difference only in the probe with no
actual action to identify is inconclusive. A broken probe, divergent
prefix or player fault makes that contrast inconclusive. One witnessed
pass suffices. With complete coverage, no opposing receipt or no
command difference on either completed probe fails this specified test.
This can miss dependence on untried values. Separately give a conservative
score leaving all received failures inconclusive.

Report per match and pooled [2a, 2b and 2c](amendment-1.md), and the
[paid unit rule](amendment-3.md) on pooled submissions as primary.
One bid buys one record so the two majority scores must agree. Give
all denominators and unidentified cases. An empty sample gives no
support. Neither repetition of these programs nor swapping their sides
makes these independent draws from a population.
