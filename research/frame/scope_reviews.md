# How to read the scope checks

The evidence here answers “What exactly did we agree to measure?” Each heading
names the printed statements it covers. The executable checks exercise the
boundaries. The proof register separately replays the results used below.
An editorial decision about a belief or a physical premise supplies no
observations for WORLD, BATH, RULER or ADVANCE.

## L-17, L-53, L-107, L-108, second-law, measurement

The four ledger entries say **belief**. The last two also appear as remarks
in the math specification. Keep the following distinctions when using them.

* 17 concerns discovery. Someone who thinks the machine was invented can
  still check the same arrows and get the same bill.
* 53 concerns an unseen natural record. Two runs that give a reader the
  same display can have different records. The projection argument in
  110c cannot tell us that a particular device has either record.
* 107 and second-law propose a physical interpretation. Double every
  positive instruction price. All rises still pay, the machine makes the
  same moves, and we have changed no bath temperature. A heat conversion
  therefore needs premises beyond the price card.
* 108 and measurement propose an identification. Copy a bit into a
  prepared zero by toggling the target when the bit is one. Repeat to
  undo it. A device can acquire a readable correlation with no one-way
  step on this pair. Identifying a durable measurement needs a further
  account of what persists and which moves remain possible.

## L-29, established, entitlement, L-63

Start with the box down. At **every** raise on **every** such run, look
back for a strictly earlier passing check of this claim. Any intervening
touch spoils that witness, even if the value comes back. A new pass after
the touch works. A check of another claim cannot substitute. A machine
that never raises satisfies that implication vacuously. A checker that
always passes may lie. Claim 31 and the established-scope remark delimit
what the run proves.

Entitlement asks a different question after the run. Identify the object,
the kept result of a check relating it to the claim and the paid placement
of that object. Later use is optional. Merely charging for a placement
does not produce the second item. In 63 the author chooses where to stop
asking for another checker. An external argument has to establish the
checker specification, the initial invariant and preservation on every
legal move. A checker's opinion of itself supplies none of these.

## L-34, structure-def, L-114a

Fix the pile and its group of allowed changes first. Identity gives
reflexivity, inverses give symmetry and composition gives transitivity of
“same”. Preserve the named relations in both directions when comparing
piles. On a pair with the swap allowed, equality survives and a marked
first element does not. Restrict to the identity and the mark survives.

For 114a compare the measure of **every measurable preimage** with its
target. For fixed positive mass, the change from velocity to momentum
multiplies each volume by the same constant (one factor of the mass per
coordinate), which cancels. The finite definition keeps_even in
ch23_even_spread.v counts preimages point by point. Its unique-preimage
test is only the counting-measure case. Doubling modulo one has two
half-length preimage intervals for an interval inside the unit interval.
The continuum calculation in the book handles the measurable case.

## box-over-base, edition-machine, levers-def

A box over a base commutes with each instruction, covers precisely the
starts and reflects stopping in both directions. The next box must agree
on equal base, instruction and current box even for unreachable copies.
Check the tally separately. A raise costs at least one, the tally never
falls, the box stays up and some reachable step raises it. The price is
a tally difference on this transition.

An edition starts at zero with an empty set of passes. A write increments
the number even on equal data. Only a successful check adds the current
number. Ask changes nothing. By induction the set contains only past or
current editions, so the fresh number has no old permission. The
fresh-editions replay checks the implication on runs.

The two-lever reading has three values. F clears 1 and G clears 2.
For a positive horizon T require each map separately to be injective on
the union of states reached in zero through T−1 moves. Testing each
depth separately would miss collisions between depths. Commutation, when
required, is on the whole state space.

## L-64, fee-bond-budget, casper-def, slot, five-count, L-65, copy-not-system

The comparison fixes the three questions before applying them to the
five examples in the printed order. This is the book's chosen convention.
It supplies no dated preregistration of a field study. Charge a fee on
the event, a bond for exposure to later forfeiture and a budget for a
finite lifetime allowance. A computational obstacle alone fills no cell.

For the copied checkpoint tree use strict ancestor votes, sum the stake
of **distinct** supporters and include equality at two thirds. Start
justification at genesis and close under supermajority links. Finality
also needs such a link to a child. Different targets at equal depth or
strictly nested intervals give the two offences. Stake is exposed to
forfeiture. Prolonged inactivity is a separate penalty. Neither takes a
fee for an ordinary vote. The timing of these penalties is a term of
the copy, separate from the proof of one-third exposure.

For the slot start at zero. Charge 20,000 on a fresh nonzero write and
100 otherwise, credit 19,900 on clearing a nonzero value, and charge
2,100 once if cold. This is the simplified uncapped schedule. A block's
allowance renews. The quoted registers, inclusion check and receiver's
proof check each require evidence but impose none of the three charges.
Hence the event terms give one bond and one fee among fifteen cells.
The replay reads every printed cell and checks the finite classification
against FiveEvents.v. Its last theorem adds a lifetime ticket to any of
the five policies. Even identical evidence can then carry a new price.
No result about a whole deployment or the Pointer thesis follows.

## L-T1, strip, pinned, recipe, paper-recipe, tree-table

Zero is an inexhaustible predecessor outside the S places. With room, a
supported empty square may be filled. Any occupied square may be lifted,
and exactly a lift without support uses one mark. Each move takes one
tick. First reach allows other pennies. A clean finish forbids them.
For pins remove the largest square, test its predecessor under one fewer
penny and recurse with the full budget only on the loose branch. Both
calls decrease the board size. The one-pin and many-pin walls use
different powers of two even when their highest pins coincide.

The two recipe definitions agree literally. F prices a clean finish and
G first reach. F decreases the distance on each recursive call and G
calls F or decreases the distance. Zero distance costs zero, positive
distance with zero places is impossible, and with one place only square
one can be reached. K ranges over positive compositions with at most
M cuts, so the cuts also number at most a−1. H takes a positive first
piece and a possibly empty suffix. Use positive targets and at least one
place for K and H. The replay compares those minima with a shortest
path search on small boards. The general proofs are T14 and T18.

A tree includes its root and has one node at height zero. Sum the level
sizes 1, 2, …, 2^h by subtracting the sum from twice itself to get
2^(h+1)−1. The triangle has rows h+1 through 1. Add the same rows in
reverse to get twice the total, (h+1)(h+2). The square requires n≥1
for its goal to exist. The external source is free in all three cases.

## L-110i, kept, computes, computes-relation

For each question test all legal futures, including the present. A
constant no counts just as a constant yes does. Subtract the questions
already kept at the start. This excludes facts already decided, and a
single quiet continuation cannot exclude a different legal branch.
Claim 110f checks the connection with return paths.

Computing a relation uses one repeated instruction, a legal start per
input and the output at the **first** stop, including time zero. No stop
means no pair. Later displays do not give more pairs. This convention
does not require the stop set to be absorbing.

## L-18, pt-lost, L-88, L-114c, physical-ct

A finite bound on distinguishable states in a bounded device is a
premise of 18. Among N+1 visits to N places two coincide, since N+1
different places would exceed N. This gives neither a measured N nor a
proof that a physical ceiling exists. The whole-step premise in pt-lost
requires injectivity. A shift on the natural numbers satisfies it while
missing zero. Discarding the outside can hide a difference, as in P18.

For 88 assume unitary evolution of the complete closed system between
measurements. Applying the adjoint to equal output vectors recovers equal
inputs. For density operators multiply on the left by the adjoint and on
the right by the unitary. This argument excludes neither measurement nor
loss in a subsystem. The finite unitary invariant-space result is 91.

114c is used only for the final-answer implication in listing (c).
Index reachable states by input and tick. This gives a countable image.
It supplies no algorithm to read the box. The physical premise supplies
a computable input map, deterministic total computable update and
computable answer box which never drops, on rejected inputs too.
The final-answers and listing replays check the conditional mathematics.

## A fixed device and the second law

The assumption in spec:device-identity concerns the same preparation
procedure for the device, the same controls and the same complete physical
reset state for every input. The chapter gives the counterexample of
scratches still identifying the input. A common displayed zero is insufficient.

To see what enters, prepare i with probability p(i). In units of k_B,
the initial entropy of disjoint alternatives exceeds their mean individual
entropy by H(p) in nats. Expand -p(i)q(j|i) ln(p(i)q(j|i)) and sum over
internal states j to get the two terms. Omit zero weights. With one common
physical finish the final entropy has no such excess. The mean entropy
flow to the bath is the same whether the trials are sorted before or
after counting. Therefore the weighted mean of the individual productions
exceeds production on the mixture by k_B H(p). Nonnegative production on
the mixture is the second physical premise. Neither premise follows from
a software instruction that writes zero.

For K distinct inputs with equal weights, H is ln K. At least one
individual average reaches k_B ln K, since otherwise the mean would
fall below it. K=1 gives zero. The conversion to dissipated work uses
positive T and the stated work relation. The formal fixed_device theorem
uses this uniform specialization. HeatChecks.unequal_costs checks that
the bills need not agree, even with the mixture inequality at all odds.
The replay uses exact binary fractions and measures entropy in units of
k_B ln 2. It includes a four-input device whose display always reads zero
while one hidden bit survives. Only one of the two initial bits disappears.
The device premise must still be tested on any actual hardware.
