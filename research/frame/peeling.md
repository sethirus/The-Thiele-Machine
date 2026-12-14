# Which histories are still possible?

A record starts two turns from the top. You see it turn once and wait
a million ticks. Can you identify the entire history? One more turn
tomorrow would still fit. Now remove every history in which both turns
occur. Among the remaining histories, that first turn identifies the
whole strip. The starting picture and the million ticks never changed.
What changed was which continuations we still had to distinguish.

Chapter 21 and the specification give the induction for every finite
remaining height. The replay uses the height as a natural number. A
legal climb lowers it, and a chosen climb from positive height uses
exactly one unit. No bound on the number of waiting ticks is needed.
The removal round for a history resting at height r is r + 1. A free
rewritable bit has no such height rule.

## What the replay checks

Run `python3 research/frame/check_peeling.py`. The source list and
theorem sets are explicit. The replay builds copied sources in a fresh
directory and checks the closed assumptions, the Coq kernel and all
three chapter examples. Examples cannot substitute for the quantified
proofs.

* **87 and 94** follow the entire state. A repeated injective step cannot
  revisit a state on a run that starts down and eventually stays up.
  With finite inside room, no finite list can cover the outside. Keeping
  a list of past states makes each lifted instruction injective, and
  the list length rules out a return for any nonempty sequence.
* **94a through 94f** cover isolation, removal rounds, a copy after any
  prescribed first turn, the counts of beginnings, the free bit and
  the gate. The checks count cups still down. Subtract from the known
  initial count to recover cups up. A first turn leaves an entire smaller
  row of choices. The gate only licenses the upper step when the lower
  history has no climb left.
* **95, 102 and 104** use different promises. The write is total even
  on written states. A partial instruction with only one possible source
  cannot merge two distinct sources. A finite totalizer needs a state at
  which to take its maximum. The replay gives a counterexample on the
  empty set. For a repeated instruction the merge is on the visited
  orbit, even if off-orbit states have no permanence rule. The periodic
  case starts the word at a down tick. Choose that cyclic rotation and
  apply the word result there. A separate chooser can make two different
  instructions look like one irreversible move.
* **99 through 101** count different landing piles, the eight-state
  example and the least number of labels. For a parked box there is a
  charge even on a single step when no two visited sources have yet
  landed together. The eight-state proof supplies an attaining pile
  as well as the upper bound for every instruction.
* **105** works for any ordered scale containing a copy of the natural
  prices, including nonnegative real numbers. A promised lower bound
  of one must fit below the corresponding price. Using the prices
  themselves attains the promise. This is a feasibility test for an
  assignment, with no claim to have measured heat.
