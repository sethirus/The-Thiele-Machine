# Which slips may go in the same drawer?

Put 000, 001, 010 and 100 in one drawer. Put 011, 101, 110 and 111
in another. You know my card is in the first drawer. I change the
last digit. Which drawer do I need now?

Starting with 000 I get 001. Starting with 010 I get 011. Knowing
the drawer was enough to answer the old question about a majority.
It lost a distinction the next move needs. Even two drawers of
exactly equal size can do that. The [three examples](../../tests/test_orbit_cards.py)
also try a partition that works and one that makes a false numerical
promise.

## The conditional argument

[Both editions](../../monograph/phase_orbit.tex) give the argument for
the restricted memory in full. This file describes what can be replayed
for PHASE-ORBITS. The [unrestricted result](Lifetime.lean) uses a
different proof. The implication from that result to an upper bound on
a subclass does not verify this route.

Build the local library in `monograph/checks/lean` with
`lake build ThieleBook.LastLayer`. From the repository root run
`python3 research/frame/check_orbits.py`. The replay uses a fresh
directory and checks the exact assumption reports. An unexpected
axiom, skipped report or compiler diagnostic fails the check.

1. [One digit](OrbitCoins.lean). Cells.couple covers both sides of the
   cutoff, with equality in the small-change case. For the separate
   binary costs the page integrates twice. PairLaw.quadratic uses an
   exponential tilt at twice the bias and the bound on the hyperbolic
   cosine instead. Both give twice the squared bias, including zero
   and one probabilities. Prefix.law allows an arbitrary unused branch
   to request a fair toss because multiplying by zero recovers its
   actual weight of zero.
2. [All digits](OrbitPairs.lean). Couple.step extends both requested
   lotteries by one position. The two marginal next-bit laws can each
   depend on their entire prefix. Seen.compare subtracts the cost of
   changing the starting law. Wide.event covers every fixed circle
   containing at least half the reference mass.
3. [What the reader gets](OrbitWords.lean). Chance.event uses the actual
   product of independent slip probabilities. OrbitMap.Action requires
   an exchange for every slip, the composition rule and reach from one
   chosen label. OrbitMap.average proves that the uniform pushforward
   is uniform. OrbitTest.cost proves that lifting the starting law
   preserves its shortage. OrbitTest.event transfers the bet. Unequal
   checks the unique winning mask and the strict failure of the
   would-be bound at 128 bits for every starting distribution.
4. [Joint directions](OrbitSpaces.lean). Slips.complete applies
   simultaneous diagonalization to a commuting family of symmetric
   translates. Slips.carry tracks an entire joint eigenvalue list.
   Drawers.act makes the finite set of its translates an action on
   labels and Drawers.ranks proves that the associated spaces have
   equal dimension. A single eigenvalue could hide different lists.
5. [What can disappear](OrbitPiles.lean). For each family the two
   starting lotteries are normalized. Their weights u and v are
   unconditional. Piles.exact_loss measures the negative part after
   averaging the actual permutations. The set used in the proof is
   chosen from the sign of this average. The clause on the reference
   lottery q is pointwise, uN + vP ≤ 2s q, where s is its family's
   mass. Dividing by 2s leaves room for a blank ticket. SpareTicket.rest
   covers a zero remainder. Packet.layer derives the exponential loss
   from these data and the overall weighted shortage allowance.
6. [Selected ticks](OrbitClock.lean). Each tick can use its own
   families. Fraction.cap allows any finite index set for the selected
   ticks. It requires a fraction c of the total duration, an upper bound
   on the sum of their losses and the entropy allowance in the original
   box. Its explicit size threshold depends on the fixed noise and test
   gap. The empty selection is included.

7. [Two wires](TwoWires.lean). A real encoding in the plus and minus
   basis suffices for a counterexample. The two codewords are
   orthonormal. Form the Bell amplitudes, transpose the safe indices
   and exchange the last memory label on both sides. The two orders
   give different entries in row zero and column five, even before a
   noisy tick. This disproves the availability of a common basis
   for every encoding. It does not violate the general lifetime bound.

8. [Sorting the weights](OrbitWeights.lean). For each group we start
   with a signed weight z and a reference weight w. We require
   |z| ≤ 2w. The fair wash of the signed weights is nonnegative,
   so the positive pile covers the negative one. Signed.packet
   constructs both lotteries and their comparison law. A pile of
   weight zero can use a fair lottery. Multiplying it back by zero
   restores each original entry. PositiveDay.build removes a whole
   family only after proving that it contributes zero to the reference
   weight, cost and loss. The missing mass is calculated for every p.
9. [Accounting for skipped ticks](OrbitReserve.lean). Choose any
   subset of the run. The amount lost during the noise alone is
   nonnegative. A local control can only lose more. Sum over the
   chosen ticks and put back the others to get an upper bound of
   one half. The analogous calculation for room uses the one-site
   estimate and the assumption that every control preserves the
   identity matrix. The final Bell test supplies the required gap
   at every selected tick. OrbitReserve.from_readings uses these
   bounds without an assumption on the total cost or total loss.
10. [Reading the actual box](OrbitReadings.lean). ReadWeights.twice
    proves the fair replacement channel gives exactly W/2. For
    any finite measurement, the two matrix inequalities of Margin.both
    give the pointwise bound. ReadWeights.read proves the entropy
    charge by applying the same replacement and measurement to the
    state and its wash. It checks the support before taking logarithms.
    If a group sees only one sign, taking the negative part after
    reading it counts the whole negative contribution. ReadDrawers.mass
    proves this without requiring rank one. ReadDrawers.build constructs
    OrbitReserve.rows from a measurement and the single-tick identities
    below. It does not take the entropy bound as an input.
11. [Flipping the actual wires](OrbitSigns.lean). The matrix Z multiplies
    each coordinate by the product of the signs of the marked wires.
    Two flips of one wire cancel. OrbitSigns.product expands the
    independent probabilities into a sum over marked sets. The next two
    equalities identify the resulting average with the channel on the
    transposed table and on an ordinary state. Moving.sampled proves
    the three averaging identities for any group measurement that
    these flips permute as specified by its actions. It also shows why
    the inverse action in the lottery works. Applying the same slip
    twice takes every label back.
12. [A drawer with two names](OrbitDrawers.lean). Divide.family asks
    every sign question about the original table and its noisy average,
    each under every possible flip. A new split leaves all earlier
    answers intact because the projections commute. Double.observe
    gives each piece a copy for every flip, each with weight 1/2ⁿ.
    Even if two flips give identical pieces, they get distinct labels.
    The weights add back to one complete measurement. Double.exchange
    proves that a flip permutes the labels within each family.
    Tally.resolve rules out cancellation of opposite signs on either
    reading. Meet.together needs commutation only for the translates
    of the original table. Every translate of the noisy average is a
    weighted sum of those same tables. Meet.one now supplies the
    measurement to Moving.sampled. Meet.ceiling derives the lifetime
    bound for a fixed positive fraction of qualifying ticks, with
    noise probability strictly between zero and one half, a fixed
    positive margin over half on the final Bell test and controllers
    that preserve the identity. The drawer labels belong to the proof.
    The sealed memory has no additional storage.

13. [Which wire changed?](OrbitException.lean). TwoCode.frame checks
    the four sign columns in the actual two-wire space. TwoCode.first
    identifies the partly transposed Bell table after encoding with
    the real table in step 7, carried through that isometry. TwoFlip.second
    takes the physical phase change on the last wire to the exchange
    in step 7. TwoFlip.example_fails pulls a proposed commutation back
    through the isometry, where the two unequal entries refute it.
14. [Keep the wrong votes too](OrbitVote.lean). A fixed set of old
    notes gives one block of the table. After the safe indices are
    exchanged, the Bell table acts as half a swap in that block.
    A wrong vote also flips both labels. Two such operations commute
    within one block. On separate blocks both products vanish.
    FourBase.initial identifies the encoded pair in these coordinates.
    FourShift.slip follows every physical phase change, including changes
    on the reserve wires. The common sign on a fixed reserve word
    appears twice and cancels. FourMove.order follows any permutation
    of the note slots. FourMix.every carries the result through every
    tick, including all branches where a vote failed. FourAttain.asymptotic
    uses the same sealed construction, now with this extra conclusion
    for the same run that passes the Bell test.

The two-wire exception limits this proof method. It neither lengthens
the lifetime nor supplies a counterexample to the unrestricted bound.
The clean combined replay checked 285 reports in 36 modules.
This replay and the separate proof of Clocks.common establish
mathematical bounds. Priority and physical observations require
independent evidence.
