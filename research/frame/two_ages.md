# What if we let the old votes vote again?

Someone sends us a bit. Then we hear nothing worth reporting for thirty-two
billion ticks. By then every one of the original copies has been in the bin
for a very long time. Could we still tell which bit they sent?

Here is one change to a published machine. When the votes have been counted,
keep the ballot papers for one more count. They will be in worse shape by
then. We can allow for that. The interesting part is that we don't need
another delivery of blank paper to do it.

This is a working proof for TWO-AGES. The [printed proof](../../monograph/second_vote.tex) appears in both editions.
The rate and finite comparison have Lean replays. Independent priority review remains open.

## Which question?

Use equations (1)–(4), Figure 4 and Supplement V of the
[October 19, 2026 manuscript by Baumann, Stein and Linnhoff-Popien](https://github.com/eybmits/fresh-qubits-memory/blob/73149301941d5360559a3500ff463dbea66ef561/paper/memory_limits_prl_2026-10-19-concise.pdf).
The [source record](../papers/source-check.md) identifies the copy.
The conclusion asks whether a quantum code can beat the classical rate
α(q) = −ln(1−q²)/2. Supplement III.G and V.C distinguish that construction's
exact exponent from the open gap to the upper bound.

At each tick discard and replace the same k input qubits, apply one fixed
unitary and independently depolarize **every** qubit with retention q
strictly between zero and one. There are no intermediate measurements,
external feedback or noiseless storage. In the computational basis, a bit
flips with probability (1−q)/2. After two such steps its retention is q².
All the states we use are diagonal, so classical probabilities give the
complete calculation. For fixed finite size the echo state is unique.
Indeed the channel has a common completely mixed component of weight
(1−q)ⁿ each tick. Each common input contracts trace distance by at least
that fraction. Starting farther and farther back therefore gives a Cauchy
sequence independent of the initial state. Starting diagonal gives a
diagonal limit.

W is the least suffix length for which **all** pairs of histories agreeing
on that suffix have final trace distance at most ε. Write W(q,k,ε) for
the supremum over allowed reservoirs. For any fixed 0 < ε < 1 we get

    liminf as k → ∞ of ln W(q,k,ε) / k ≥ α(q) + α(q²) > α(q).

In fact any fixed number d of ages gives the sum of α(q^j) from j=1
to d. This improves the achievable exponent in that manuscript. It does
not determine the optimal exponent. The circuit is a permutation that
works on ordinary classical bits too. Claiming a separation from classical
machines would get the comparison backwards.

## A fixed reversible step

Take odd r. Use k=r+2 fresh wires and n=k+2r total. Two fresh wires
select an instruction. The remaining fresh string z is prepared as r
zeros. Call the memory rows x (young) and y (old). If c is the instruction,
use the following permutation on all basis words, even when z is dirty.

    (c,z,x,y) ↦ (c,y,z XOR r copies of f(c,x,y),x).

The outputs reveal c, x and y, so we can calculate f and undo the XOR.
This gives a unitary without a work tape. It specifies a full unitary
as allowed in equation (2). Its gate count and circuit depth are separate
costs. The discarded row goes through noise with everything else before
the next replacement.

* 10 and 11 store 0 and 1.
* 01 takes a majority of x alone.
* 00 chooses the more likely original bit from x and y. Break ties
  in favor of zero.

For that last test compare two products. If a proposed bit agrees with
a digit of age j, give that digit factor (1+q^j)/2, otherwise (1−q^j)/2.
Multiply over the two rows. We specify a finite truth table once for the
chosen q and r. No fresh register stores a running likelihood.

Choose identical remote pasts. Store opposite bits once. Follow each by
the same L inputs, first 01, then L−1 copies of 00. Thus the fourth
instruction is an explicit common warm-up signal. It carries no clue to
the bit. We could keep just the original three symbols by storing each
bit twice, followed by L identical joint votes. That variant changes two
past inputs. Finally test the noisy rows by the same joint vote without
writing anything. This last test is a diagonal observable. It needs no
extra refresh.

## The mistake that would spoil the proof

Once a vote goes wrong it can put an entire wrong row into the next
election. Nor are successive votes independent, even when they agree.
Multiplying the chances of winning them would be unjustified.

For each possible sequence of physical flips, draw a second run on paper
with precisely those flips. **Always** write the original bit in this
second run. Still record how each vote would have gone. Through the
first wrong vote the two runs have identical inputs to the voter.
Consequently a wrong final answer implies that at least one of the
recorded votes in the second run was wrong. This argument uses its
unconditional probabilities. Conditioning on a run of earlier successes
could bias the rows.

At a specified vote in the paper run the two rows have disjoint noise
histories. Each was written from fresh zeros and follows its own path
through the swaps. The young row has had one noise step and the old row
two. Let P and Q be the two distributions for the two original bits.
On any word where we get the answer wrong under P, P ≤ Q. Thus the
probability of error is at most the sum of √(PQ) over all words. The
same argument works under Q, even with ties. Independence **within this
one vote** factors that sum. A single digit of age j contributes

    2 √[((1+q^j)/2)((1−q^j)/2)] = √(1−q^(2j)).

So the first vote costs at most exp(−r α(q)) in error probability.
Each of the remaining L−1 votes and the last read costs at most
exp(−r [α(q)+α(q²)]). Add them. If this total is e, the event “read
one” has probabilities at most e and at least 1−e. Trace distance is
at least 1−2e.

Take L equal to the floor of (1−ε) exp(r [α(q)+α(q²)])/4. Eventually
the first error term is strictly below (1−ε)/4. Hence W > L. Rounding
r down to odd leaves at most one unused fresh wire. Divide the logarithm
by k and take the lower limit.

For fixed d keep d rows, shift them in the same way and discard the oldest.
Store the bit d times before the common suffix. No warm-up selector is
needed. At a given vote the d noise paths in the paper run are disjoint
and the same product now has d factors, each raised to r. There are L+1
tests including the final one. The preceding choice of L with the longer
sum works for all sufficiently large r. This uses n=k+dr. Taking the
supremum over fixed d gives the infinite sum as a lower bound since n is
free in the maximum. The sum converges by −ln(1−x) ≤ x/(1−x) and geometric
summation. No single reservoir needs infinitely many rows.

## Check the yardstick too

In the paper's one-row construction, after the first common input
the memory is a mixture of noisy repetitions of a bit. Each further
common keep step updates its mixing weight by a binary symmetric channel
of error p, the ordinary majority tail. A common store sets the weight
difference to zero. Hence after L−1 common steps the weight difference
is at most (1−2p)^(L−2) for L ≥ 2. On the last step the former memory
is all that can survive the replacement. The two final **whole** states
are mixtures of the same two outputs, with that weight difference.
This proves the same upper bound even for someone who can see the
outgoing row. Bounding just the one-wire signal in equation (6)
would give the wrong direction for this purpose.

For odd r the leading wrong count (r+1)/2 alone has probability at least

    √[(1−q)/(1+q)] exp(−r α(q)) / (r+1)

because the largest binomial coefficient is at least 2^r/(r+1).
Together with the first-vote bound and (1−2p)^m ≤ exp(−2pm) this
bounds the one-row exponent above by α(q). The paper gives the lower
bound for ε < q. Alternatively test the majority of the final row
and add the L+1 risks to get the lower bound for every fixed ε < 1.

## Seventeen fresh wires, retention 9/10, threshold 1/100

The reference has 32 wires. The new machine uses 47. Both refresh 17
per step. Padding the old machine with 15 untouched spectators in their
mixed echo state changes no distance. This compares two explicit machines,
leaving open what other uses of the extra wires could do.

1. [Count the wrong votes](two_ages.py). For r=15 the first probability is
   below 183/10⁹ and the second below 701/10¹³. Multiply each pair of
   binomial probabilities for counts i,j and compare to counts 15−i,15−j.
   Charge ties on both sides. The sum bound gives distance above 0.019 at
   seven billion common steps. For the reference at thirteen million
   steps put m=12,999,998. Bound (1−2p)^m above by the reciprocal of the
   first ten terms of the binomial expansion of (1+2p)^m. This is below
   0.009.
2. [Follow even the wrong votes](reservoir_walk.py). Just before noise
   keep the number h of ones in the row moving into second place and the
   new bit b. There are 32 cases. The two rows after noise are independent
   conditional on these data **in their counts**. In a row with h ones
   the weight for i ones is the coefficient of t^i in
   (19+t)^(15−h)(1+19t)^h divided by 20^15. For the young row use 15b
   in place of h. With new counts i,j the destination is (i,vote(i,j)).
   Start after the first young-only vote with (i,majority(i)), where i
   comes from the noisy store. Take L powers of the transition matrix,
   counting the last vote as a read. Round every nonnegative entry down
   to a multiple of 2^−96, both initially and after each matrix product.
   Multiplication preserves entrywise lower bounds. Never normalize.
   For L=32,000,000,000 the two correct-answer probabilities each have
   lower numerator 40061196249359314815026991056 over 2^96. Add the two
   and subtract one. The resulting distance exceeds 0.011. Thus this
   example gives more than 2,460 times the reference depth at this k.
   This says nothing about physical time per tick.

Run both scripts with Python 3 and run
`python3 -m pytest tests/test_reservoir_ages.py`. The [tests](../../tests/test_reservoir_ages.py)
also follow individual noisy wires for small cases without compressing
them to counts. The two calculations are different checks in this
repository. Neither constitutes independent external review.

## A short certificate for the long walk

A second way of proving the 32-billion figure uses just one step of
the matrix. Pick a number s(h,b) between −1 and 1 for each of the 32
cases. Use the sixteen integers in [Ages.card](Ages.lean) divided by
D = 10¹⁸ for s(h,1), in order from h = 0 through 15. Use −s(15−h,1)
for s(h,0). To find the numbers we started with the sign of b, took
six steps of expected scores and rounded. Their origin can be forgotten
once the following checks pass.

Let λ = 1 − 140128867/D. The expected score after one step differs
from λ times the present score by at most 4/D **for every starting
case**. Here is how to check a row by integer arithmetic.

* If the old wire string had h ones and now has j, count all possible
  numbers t of surviving ones. Their weights are
  C(h,t) C(15−h,j−t) 19^(t+15−h−j+t). Sum over valid t.
* Multiply by C(15,i) times 19 to the power i if b=1 or 15−i if b=0.
  This counts the young row. Multiply by the score at (i,vote(i,j))
  and sum over i and j. Divide by 20³⁰ to obtain the expectation.
* To avoid negative numbers, the checker uses D(1+s) for each score.
  Then the desired centre for the next number is λ D(1+s) + (1−λ)D
  with tolerance four. The added constant is essential.

Immediately after the first vote, a correct write of one has h ≥ 8
and score at least 0.999998. A correct write of zero has score at
most −0.999998. A mistake has probability below 183/10⁹, and it
can shift a score by at most two. Half the difference of the mean
scores therefore starts above 0.999997. Call this half difference g.
By averaging the checked inequalities under each distribution,

    g(next) ≥ λ g(now) − 4/D.

Induct to get g after L steps at least λ^L g(start) − 4L/D.
For L = 32 billion, split the power into a thousand blocks of
32 million. Bernoulli's inequality bounds each block below by
1 − 32000000(1−λ). The thousandth power of this last fraction
exceeds 111/10000. Consequently g still exceeds 0.011.

Can we see this score from outside? Yes. At the last test count i,j
on the two noisy rows and report s(i,vote(i,j)). This is exactly the
last transition used above. No access to the preceding vote, noise
or discarded wires is needed. Any observable bounded by one gives
a lower bound on trace distance equal to half its mean gap. This
certificate and the matrix calculation use different final tests.

## Which parts can be checked mechanically?

Use Lean 4.28 from the project environment and run
`python3 research/frame/check_reservoir.py`. The script builds the
modules again in dependency order, checks each assumption report, and
fails if any expected report is missing or differs. For the probability
calculation, read these four steps together.

1. [AgeRisk](AgeRisk.lean) samples a pair of independent flips for each
   digit of each newly written row. Its second use retains the first
   flip. For each proposed original bit multiply the factors
   √(1−q²)/(2P) over digits, where P is that digit’s probability given
   the proposal. At age two replace q by q². The product for one
   proposal is the reciprocal of the other. On a wrong vote the
   product for the true bit is at least one.
2. [AgeRead](AgeRead.lean) fixes the original bit in the margin run.
   A wrong final answer implies a wrong count on the same sheet in
   that run, by [Ages.first_error](Ages.lean). Sum the products over
   votes. That sum is at least one on the bad sheets and nonnegative
   on all others. Its exact mean is the bound in the printed proof.
   The last unused random draw makes the indexing uniform and has
   probability mass one.
3. [AgeRate.suffix](AgeRate.lean) turns the mean into a gap above
   tolerance for every positive common length satisfying the two
   explicit size inequalities. It also checks the strict improvement
   over the one-age coefficient.
4. [AgeWires](AgeWires.lean) gives the actual gate on arbitrary basis
   words, including dirty delivered wires for the inverse. With a
   clean delivery it follows the scheduled controls through the
   final test. The choice between the two products is proved
   equivalent to comparing the likelihoods. The starting rows and
   the ignored noise on the first outgoing ballot can differ between
   the two histories.

### Why three, four or a hundred votes also work

A vote can go wrong today and again tomorrow because the same damaged
digit gets counted twice. Multiplying today's risk by tomorrow's would
be a mistake. Try the [three-row check](../../tests/test_reservoir_ages.py)
with one digit in each row. Even when we insist on writing the right bit
at every tick, the two errors occur together more often than the product
of their chances. The check runs all 512 live patterns for each bit.

* [AgeFlips](AgeFlips.lean) follows one digit through j flips. Each flip
  multiplies its mean sign by q. Its sign after j flips therefore has
  mean q to the j. [AgeSlots](AgeSlots.lean) checks which flips belong
  to which digit. In a single vote they use distinct places on the
  random tape. Across votes a digit brings its damage along.
* [AgeShift](AgeShift.lean) gives the permutation and its inverse with
  d+1 rows. Write the true bit d+1 times. On a second sheet always
  write that bit, even after a bad vote. Through the first mistake the
  two sheets agree on the evidence. [AgeVotes](AgeVotes.lean) adds
  the risks on the second sheet, including the final read. This gives
  the gap 1−2(L+1) exp(−r S), with S the sum for those ages.
* [AgeRule](AgeRule.lean) verifies the likelihood comparison, counts
  wires and allows a different starting mixture on each side.
  [AgeDepth](AgeDepth.lean) chooses the odd row length and reserves
  two command wires, with at most one fresh wire left over.
  [AgeSeries.achieve](AgeSeries.lean) proves the order of choices.
  Pick any nonnegative rate below the infinite sum. One finite number
  of rows then works for every sufficiently large fresh budget. The
  same file compares two proposed upper coefficients by summing their
  terms. The channel inequality needed to use them is a separate step.

### Put both readers at the same tick

How much of the gain could be a lucky choice of seventeen wires?
[OldRate](OldRate.lean) pairs each losing count with its mirror image.
It bounds the chance of losing by exactly one ballot from below using
the average binomial coefficient. [OldWidth](OldWidth.lean) shows that
the resulting factor linear in the budget eventually fits inside any
positive allowance in the exponent.

Now pick a rate strictly between the one-row and two-row rates.
[AgeCompare.strict](AgeCompare.lean) uses that same rate in both
arguments. At every sufficiently large budget k there is a common
length L at which the two-row reader still distinguishes the two
messages. At this very L the one-row mixture cannot clear the threshold,
even with any odd row length fitting k, any common sequence of keeps
and stores, and any two conditional chances for the final test. The
comparison gives the newer design more internal room. It compares
these two rules for handling a delivery. It leaves the best possible
use of the room open.

### The finite comparison

* [AgeCoins](AgeCoins.lean) gives a digit twenty equally likely faces,
  nineteen to stay and one to change. For any arrangement of fifteen
  bits and any payoff on the count, it proves that summing over the
  individual flips gives exactly the count weights. [AgeKernel](AgeKernel.lean)
  first keeps the actual young word to be damaged again. It proves
  equality with the table at every length by applying the count identity
  twice per vote, once on each independent set of new flips.
* [ScoreFaces](ScoreFaces.lean) starts one step earlier. For each
  pair of input and output words multiply the chances at the individual
  wires. Summing over one digit gives nineteen copies of the
  unchanged payoff and one of the changed payoff, divided by twenty.
  Repeat for every digit and then for both rows. This works even for
  a reader who cares which digit changed. Keeping the young word
  intact until its next vote gives the same answer as the count
  calculation for any number of votes, including 32 billion.
* [AgeTable](AgeTable.lean) turns the integer counts into a normalized
  probability law on the 32 cases. [AgeGap.long_read](AgeGap.lean)
  proves the gap above 11/1000 at 32 billion joint counts. Its yes
  probability uses the shifted score S/(2D), where S = D(1+s). This
  puts each value in [0,1] and the added constant cancels in the gap.
  The same argument covers paths with wrong votes.
* [OldWires](OldWires.lean) gives the old reader the whole surviving
  word before the last operation. It derives the two mixing weights
  from individual flips for any sequence of keeps and stores. The
  reader can choose a different chance of saying yes at every word.
  [OneRow.upper](OneRow.lean) allows arbitrary initial weights and
  final conditional yes probabilities in [0,1]. A common store erases
  the difference, while keeping contracts it by 1−2p. The final
  difference is multiplied by at most one. To double-check the printed
  ten-term estimate, split off 500 blocks of 25,999 of the 12,999,998
  intermediate ticks. Each block contributes at most
  1/(1+25,999·2p), by (1−2p)(1+2p) ≤ 1 and Bernoulli's inequality.
  Dropping the remaining 498 factors can only enlarge the bound.
  Clearing denominators gives the integer comparison in
  `OneRow.powers`, hence a gap below 9/1000.

### Does the matrix give the same answers?

Take an arbitrary probability distribution on whole words, including
the input port. Put the probabilities down the diagonal of a matrix.
[AgeNoise](AgeNoise.lean) applies the one-qubit depolarizing map to
each little matrix with just one entry set to one. Multiplying their
entries gives the independent channel on all the wires. The off-diagonal
entries of a diagonal input stay zero. Each digit stays the same with
probability (1+q)/2 and changes with probability (1−q)/2. The same
file checks both inverse identities for the permutation matrix.

[AgeChannel](AgeChannel.lean) discards the previous delivery by summing
over its matching row and column indices, then installs the next basis
word. It proves equality of the matrix and probability calculations
for **every finite list** of such deliveries, at fixed permutation.
The [five-wire test](../../tests/test_reservoir_ages.py) checks a tiny
box two ways. One calculation mixes each digit with a fair coin after
tracing it out. The other lists every mask of flips. They agree entry
by entry, including the spent wires, in exact fractions.

What about a history with no first delivery? Take two different starting
distributions. Even if they have nothing in common, every possible
word of n digits gets at least ((1−q)/2) to the power n after the next
tick. Subtract that same amount at every word before comparing the two
answers. It cancels. The sum of the absolute differences can therefore
shrink to at most 1−(1−q)ⁿ times its previous value.
[AgeEcho.contract](AgeEcho.lean) proves this subtraction and the
normalization. [AgeHistory.reservoir](AgeHistory.lean) puts the most
recent delivery first on the list. Starting N ticks back or any earlier
gives answers differing by at most twice the Nth power of this factor.
Every coordinate converges, the answers add to one, and the starting
distribution may even change with N.

What if we start with a quantum superposition? Take one entry with two
different labels. [AgeOff](AgeOff.lean) and [AgeDecay](AgeDecay.lean)
follow it through a tick. The permutation keeps the labels distinct.
Discarding a wire either kills the entry or leaves the labels different
on a remaining wire. Each differing digit contributes a factor q under
noise. The sum of the absolute values off the diagonal shrinks by at
least this much even if we take no credit for cancellation. The gate
matters here. A Hadamard gate could turn a relative sign into a different
probability on the diagonal. Our permutation cannot.

[AgeState](AgeState.lean) bounds each starting entry by one using the
columns of a square root. So after N ticks even the sum is bounded by
the number of entries times q to the N. [AgeStart](AgeStart.lean)
takes the limit for arbitrary density matrices, including a different
one at each horizon. [AgeTest](AgeTest.lean) gives both directions
between a quantum yes/no measurement on a diagonal state and a biased
coin for each word. [AgeEnd](AgeEnd.lean) keeps the same limiting
distribution for every finite continuation and final measurement.

### From the wires to the comparison

* [AgeLayout](AgeLayout.lean) counts the command, blank, padding and
  stored wires and implements the permutation. If a question looks
  only at the board, summing over outgoing wires gives one. For a
  question about the whole box we keep those wires.
* [AgeStream](AgeStream.lean) and [AgeRing](AgeRing.lean) give each
  flip two addresses. At tick t in row j, the ballot was born at
  t−j. For a fixed row, subtracting j modulo the length of the run is
  a permutation. Wrapped addresses occur before a relevant ballot can
  arrive in that row. [AgeBallot.exact_mean](AgeBallot.lean) shows
  that these initial contents have no effect after the stores. This
  is why we can use independent flips without pretending successive
  votes on one piece of paper are independent.
* [AgeMemory.rate](AgeMemory.lean) supplies a fixed row count and
  a threshold budget for each rate strictly below the sum. Above
  that budget the machine has exactly k fresh wires, including at most
  one padding wire. The code numbers rows from zero, so d+1 is the
  number of rows and k+(d+1)r the total size. Each history first fills
  all the rows with stores of the chosen bit and then has the same L
  blank commands. The read separates the messages for any two earlier
  histories. This is the growing-budget construction. The finite
  example uses a different warm-up.
* In Supplement V, equation (S15), move the two command wires to
  the front of each word. The resulting permutation is the one-row
  case of the same gate. [OldBin](OldBin.lean) counts subsets of
  flipped digits. [OldMajor.misses](OldMajor.lean) compares the two
  actual likelihoods on every word and gets the binomial tail for
  either message and every odd length. [OldMix](OldMix.lean)
  checks both keep codes and both stores.
* [OldLast](OldLast.lean) starts with the last test of all the wires,
  including the departing votes. Once that step is pulled back, all
  it needs from the previous box is its one remaining row. Each keep
  before that contracts the difference of the two conditional means
  by 1−2p. A store makes it zero. [OldEnd.ceiling](OldEnd.lean)
  averages the first common write over two arbitrary pasts. The bound
  has exactly L−2 factors. [OldFixed.all_tests](OldFixed.lean)
  specializes it to thirteen million steps and the threshold 9/1000.
* [AgeMatch.separation](AgeMatch.lean) puts the two machines side by
  side at one L for every sufficiently large k. Any fitting odd
  one-row device of this family falls within tolerance for every
  final test. One test on the two-row machine exceeds tolerance. The
  conclusion allows more internal storage on the second machine.
  It does not bound arbitrary one-row algorithms.

### Where the last vote happens

There is an easy way to give the new box an extra turn by mistake.
Send one store. The first common delivery asks for a vote on the young
row alone. The next 31,999,999,999 deliveries ask for joint votes. Then
stop. The two rows at the output have already gone through the noise.
Count their ones, do the last joint vote as the reader, and use the
score for that count and verdict. This last question needs no delivery.

[ScoreGate](ScoreGate.lean) gives the permutation and its inverse on
all inputs, counts the wires and sums out the outgoing row only after
applying noise. [ScoreRun.simulate](ScoreRun.lean) works backwards
from the question. Each joint command contributes one more pair of
independent draws. At the first command the older row is ignored, so
all its probabilities add to one. This removes the dependence on the
memory before the store. [ScoreRead.separation](ScoreRead.lean)
checks the chance of yes lies between zero and one on every word,
realizes it as an effect on the entire box and proves the gap above
11/1000 in the limit from arbitrary starting states. This is an exact
inequality in the specified model. We have no measurement on hardware.

[AgeCases.fixed](AgeCases.lean) separately gives the achievable rate
for each fixed row count including one. [AgeCases.upper](AgeCases.lean)
rules out every larger exponent for the original repetition rule.
The rate proof can use repeated stores to fill the rows. The finite
proof above needs just one store.

## What remains for the synthesis

The [shared ceiling](synthesis.md#the-bell-and-the-box) charges a fresh
experiment against a reserve and tracks remaining recoverability. Here the
same ballot can be used twice, and its later noise is correlated with its
earlier use. The forced-write comparison gives a lower bound on what such
reuse buys. The proof above does **not** apply the shared ceiling to that
reuse. Doing that requires a bound on losing the remaining distinction
that charges only the fresh supply, with no repeated charge for the
same old paper. The [upper calculation](reservoir_limit.md) tackles this accounting question separately. The comparison of models, the best attainable exponent,
and a proof using the synthesis remain separate obligations.
