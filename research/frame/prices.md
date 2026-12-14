# Which price follows from the move?

Start with two different questions. Did the lamp come on? Did two
starts land together? A switch can turn a lamp on and still let you
work out where it started. Press a stamp twice and you can put two
charges on the bill with only one change of answer.

Run `python3 research/frame/check_prices.py`. The [replay](check_prices.py)
lists the exact reports for each claim and printed statement. It builds
the sources once in an empty directory, checks the assumption reports,
runs coqchk and then checks the examples. Each identifier it prints
has passed all those checks. The examples illustrate the proofs.
Each line of the ledger keeps its own scope.

## The whole start and the price card

* **3c.** In chapter 1 the instruction address matters. The proof in
  ch01_whole_state_and_rule gives the state and update, works the
  register loop and tries a substitution and a term at rest. The
  specification makes the choice of reduction order explicit. There
  is no assertion of equal running time or of a translation theorem.
* **13 and 14.** In [Prices.v](Prices.v), chairs needs only a finite
  cover of the YES states. An incoming arrow from NO either displaces
  a YES or meets another arrow. On the three cards it does both.
  The YES in this example means precisely card T1. For any machine,
  merged takes the event to be a pair of distinct starts with equal
  finishes. The least price for that event is one exactly where it occurs.
* **14b.** The three lists in chapter 3 and the proof after the squeeze
  use the very same instruction. In ch03_same_list the largest pile
  fixes the number of tags. Within a pile use different ranks. Across
  piles reuse the ranks. Kept YES, at most two starts per finish and
  a new YES somewhere on each merging move give equality of all three
  lists. A larger pile can require two bits even though the toll is one.
* **15.** A shift of the natural numbers has infinitely many YES states.
  A swap can revoke YES. A free stamp breaks the merge rule. In each
  case the incoming NO becomes YES for free. The strip, coin and stamp
  are separate tests. They do not make all devices finite.
* **16 and 51b.** Worst tests a pile by every finite list of distinct
  starts in it. A pile exceeding the cap supplies a finite violation.
  The empty list costs nothing. Take a logarithm only on a positive
  count. Spread partitions a trial by its destinations, even if the
  ambient machine is infinite. Squeeze takes the largest actual pile
  in the finite list of chairs. Its size times the number of chairs
  covers all arrivals. The integer product avoids rounding a logarithm.
  Both directions of the four-card example are checked. The run count
  uses consecutive images and derives a collision on a visited row
  from any strict loss, including a loss before the last move.

## The smallest box and its cups

* **19 and 20.** An initially upright cup cannot distinguish an empty
  run from a stamp. Starting down is a choice. With two states and a
  strict gain, the first move out of the starting state must fix its
  destination. Two_boxes allows every preorder and any price above
  the floor. No_toggle excludes every choice of reading, starts and
  price. Coin also allows the old state to land on itself. In particular
  the one-place lift works. A stopped reading on the original machine
  needs a working allowed start that actually stops. Working_witness
  checks the necessity and Stopping.membership supplies sufficiency.
* **20b, 20c and 21.** Any_question tests the actual destination.
  Free gives comparison both ways, with equality for the Boolean
  reading. Minimum, unique and counted use a price per instruction.
  Once uses the stronger premise that YES stays YES. The classical
  decision argument in Prices.v can decide an arbitrary proposition.
  It permits the mathematical least list on an infinite domain and
  supplies no algorithm for finding it.
* **23, 23b and 33b.** Compare every threshold, including the one at
  the starting level. The resulting relation recovers the order.
  Recovering the label requires antisymmetry. The free swap is checked
  on the preorder with two distinct but equivalent labels. The chain
  construction drops the always-up cup. Threshold_row checks the
  comparison, and chain_bits_exact checks the matching bound.
* **24, 24b and 24c.** A newly raised cup witnesses a strict exit
  even when the reading is allowed to fall elsewhere. Counting works
  under that weaker premise. Forcing a merge additionally needs
  permanence and a finite cover of the destination cup. The three-level
  example rules out a single Boolean label and a fixed join target.
  For the fan and crown, ch05_how_many_cups checks the lower bounds
  and the actual rows of cups, separately for naming and showing order.

## Who can read what remains?

* **25, 26, 26b and 26c.** In [Landing.v](Landing.v) look twice and
  the display is back where it started. On the two correlated states
  reached from blank even a wipe is injective, though its price
  must cover collisions elsewhere. A watcher can narrow two candidates
  to one for free. Rows bounds the machine's own possibilities along
  any instruction list. The eight-state stamp and the three-state
  ring check both numerical boundaries. SynchronizedCapacity needs
  distinct starts, no merging within a tick and a common first finish.
  It does not assume a permutation of the entire space.
* **27a.** ch06_merged_or_moved counts occupied cells in a grid. The
  resulting product bound covers arbitrary finite counts. The version
  in whole halvings assumes powers of two. In the two-bit example
  both methods on the page leave the same pair of complete finishes
  when the spare starts blank. The probability statement in 27
  requires a separate entropy proof.
* **27b, 28b and 30.** An answer constant on each picture can be read
  by choosing representatives. Reader takes this choice explicitly
  and asks for a default off the image. Actual needs none. Neither
  constructs a search algorithm. Opposite answers behind the same
  transcript rule out simultaneous soundness and completeness. A
  sound checker rejects that transcript. The album proof uses the
  same moves on the two runs and the tile moves preserve the stamp.
  The flag proof requires a starting state. The two equations on the
  setter keep the picture fixed and change the flag. Second_hidden
  shows why they need not preserve another hidden bit.
* **28 and 28a.** Apply the clerk proof to steps viewed through pairs
  of pictures. Charge for any possible rise, or only for a nonempty
  tray of certain rises. These prices agree on observed pairs exactly
  in the absence of a clash. Tight counts only the charges on steps
  without a rise and gives the matching lower bound for any list.
  For a sequence of checks the running AND and the first-success
  stamp answer different questions, including on the empty prefix.
* **51, 52 and 52b.** A bare move that preserves distinct starts
  forces a whole-machine collision to occur within a single picture.
  The identity view of the stamp shows why that premise matters.
  AxWindow tests a counter whose parity reveals movement while hiding
  position. Its finite enumeration needs lists of all states and moves
  and equality of observations. The general construction takes a
  decision about observable rises as input.

## What does Chapter 19 pick out?

* **70.** Draw the passing events as loops round reachable dots.
  [Passing](Passing.v) lets you choose any family of loops. If two
  qualify as pointers, each fits inside the other on the reachable
  dots. If the only passing loops surround different single dots, no
  loop qualifies. This includes the particular copying and reliance
  test in the kernel. The two-dot counterexample concerns the general
  test. It makes no claim about which events real readers rely on.
* **Separate carriers.** Put the slip for reader $j$ from world $j$
  into a new world. Every reader sees the same thing as in their
  chosen world. The new world belongs to the whole product. A machine
  writing identical marks on both slips may never visit it.
* **72.** [SixPrices](SixPrices.v) proves the entire family of prices
  in the book. Four loops cost zero and the flip from blank costs one.
  The remaining entry can be any natural number. On this diagram the
  endpoints identify both moving arrows. The two loops at twice both
  cost zero. This explains why the kernel can ask for a price determined
  by endpoints even though the book gives the start and the move.
  Smoothing once from the middle position forces the free entry to
  zero under the ceiling. At zero, adding the prices along any run
  counts exactly the raises.
