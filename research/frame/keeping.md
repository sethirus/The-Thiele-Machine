# How much of a point comes back?

Chapter 0 offers two tests. Lift the top slip and see if you recover the
previous pile. Then ask whether every pile you can describe could have
arrived by that move. A pile with OPEN on top passes for a possible start,
but cannot be a finish. This is where recovering the past and finding a
past part company.

## What each proof checks

* **P17 and P18.** If the point must close from one specified start and
  preserve each shut answer, restriction to the destination answer gives
  an injection of outside states with a missing place. Otherwise the open
  start would collide with an already shut start. For the converse send
  the specified start to the missing place, use the injection along the
  destination answer, and leave every other pair unchanged. The Coq
  construction uses decidable equality. [Spare.exact](Spare.lean) proves
  the equivalence for arbitrary outside types using classical case analysis.
  With both starts possible beside every one of d settings, forgetting
  which road entered a common answer would identify two whole states.
  Consequently the 2d outside finishes are distinct. A new place per
  later tick follows by cancelling back from a repeat. Repeated doubling
  does not follow.
* **P18a–e.** On a finite pile the length after k moves is the old length
  plus k. On an infinite pile, start open. After k moves the first k
  entries are shut and entry k is open. This distinguishes any two
  times, including with different instructions. An endless pile of yeses
  is fixed by every move. [Keeping.v](Keeping.v) checks both boundaries.
  With finitely many states a lossless run returns to its start.
* **P18f–i.** Quotient and remainder by three recover the old number
  and the old dot. A different representation can still recover the
  entire old state. Keeping a preimage under each new result works for
  any map. Two merged starts times a finite nonempty inside cannot fit
  over one result with that same inside. The general count uses a list
  without repeats and does not assume an equality test. On a two-way
  string the inverse shift exists. The window at tick k reads position
  −k, so the condition on the incoming entries is necessary and sufficient.
* **P19b.** [Spread.room and Spread.two](Spread.lean) count the shares
  sent from two disjoint sets of equal size into the same set of finishes.
  With nonnegative entries and every row and column summing to one, the
  receiving set has at least their combined size. All final dots agree,
  so each such column names a different outside setting. An already full
  shut region cannot receive positive mass from OPEN, by
  [Chairs.no_entry](Chairs.lean). For a countable pile, the claim that
  every injective step must be onto is a condition imposed by the thesis.
  The pile supplies a counterexample to deriving it from injectivity.
* **P20–P25.** The positive price is stipulated. Taking the open and yes
  starts with seven marks to the same yes with eight shows that a tally
  by itself fails to preserve the road. The general proof allows any
  outside update independent of the road. The successor clock itself is
  injective, misses zero and has no finite list of all its states. Its
  shut reading has just two values.
* **P26 and P26b.** Asking whether the record has reached a particular
  attained level gives the latch move. A reader given the same account
  with or without a visitor cannot always determine which case occurred.
  The interpretation of Abbott remains a reading of the story.

The proof for arbitrary sets of joint starts is the restriction of the
outside coordinate to the pile with one common visible finish. Equal
outside results there imply equal whole results. This also covers infinite
piles. The finite Cartesian product count is checked separately.

## Reproduction

Run `python3 research/frame/check_keeping.py` in the repository. One
fresh build supplies the proofs for this group and the earlier
[opening claims](point_checks.md). Each ID requires its own set of named
results. Every Coq report must be closed and the kernel must accept the
modules. Lean's exact assumption reports are checked, including the
standard classical basis and the axiom-free restriction proof. The six
example programs supplement the proofs. P19, the physical assumption,
and P27, the historical citations, remain separate reviews.
