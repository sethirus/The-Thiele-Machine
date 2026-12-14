# Does a stop require one special tape?

No. Start with a rule that gives at most one next state. Its answer can be
missing on any number of states. Read “stopped” exactly there. For the book's
clock, let each of those states stay where it is. An already stopped tape
keeps its own writing. Nobody has to compare it with the other stopped tapes.

## Reading the replay

Run **python3 research/frame/check_stopping.py**. It compiles the kernel and
the deterministic proofs from source in one empty directory. It checks each
named assumption report, rechecks the objects with coqchk and checks the
chapter's examples. The [list by claim](check_stopping.py) identifies which
proofs go with each entry in the register. The [additional proofs](Stopping.v)
take excluded middle as an explicit argument where a classical case
split is needed. The alternative about an entire infinite run gives no
algorithm for predicting which case occurs.

* **1, 2, 11 and the definition entries.** These are choices. Compare the
  reading, natural prices, starts and three conditions with AxCore and
  AxThiele. The Boolean comparison in the kernel implements a preorder
  with reflexivity and transitivity. It does not implement an arbitrary
  undecidable comparison. The fresh and meeting definitions use the
  indices of the sources. Neither prices nor the running bill change the
  state on which the reading is evaluated. Historical attributions have
  separate evidence requirements.
* **3 and 5.** An undefined arrow is different from an arrow to the same
  tape. The latter meets the incoming arrow, if there is one. A working
  start that stops gives the required gain. For a single instruction,
  membership at every positive price and necessity of that price both
  follow for the original state set. No extra flag enters the definition.
* **4 and 6.** A repeated landing either repeats its incoming step, visits
  the start or joins two arrows. Only the last two possibilities survive
  at the first repeat. The step law also gives the period. With a permanent
  rise a return to the start is impossible, since sufficiently many laps
  carry us past the rise. Cancel a repeated pair of landings one step at a
  time. If no two sources through n meet, the landings through n+1 are
  distinct. A list of N states therefore forces a meeting by source N−1.
* **7, 8, 11b and 12.** In the hotel, iteration adds the number of ticks.
  More generally an injective move entering YES sends the YES set into
  itself while missing the entry state. The orbit of that entry gives
  infinitely many different YES states. With a finite cover of YES, two
  sources drawn from YES and the newcomer must meet. This only needs
  a finite YES set. On the four-state example, 4 alone enters 5a while
  5a and 5b both enter 5b. Pricing collisions per source can leave 4 free.
  Pricing NEXT charges it at 4. The cut strip checks all choices at 8.
* **9.** Use the last working state as the entry. In CompleteHost,
  retaining L distinct source steps requires at least L holding places.
  For the converse take T=1 in SharpHost. Starting at index one, the K
  holding nodes give K distinct arrivals. Arrival K+1 repeats the last.
  At K=1 the first source is the entry itself.
* **10.** A repeat by time N cancels back to a period of at most N.
  To undo a walk first undo its tail, then repeat the first instruction
  one less time than its period at the starting state. No inverse button
  is assumed. A reading preserved by every instruction is preserved
  along this return path as well, so a strict rise is impossible.
