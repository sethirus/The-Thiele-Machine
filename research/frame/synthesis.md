# What would the next calculation gain?

## Where does the definition earn its keep?

[The two desks](../../monograph/button_room.tex) make the same promises
on their lids. A permitted start can reach a higher reading. If every
press preserves distinctions and uses fixed wiring, a finite set of
reachable whole states cannot stop growing during the promised time.
Otherwise each button would permute that set. Running a raising word
around its cycle would bring a strictly higher reading back down.
This is where the Thiele machine's rising run and monotonicity enter.
With d starts we therefore need at least d + T whole states by press T.

Which desk can I afford? The reading and its price leave that question
open. Keep the whole internal state, count the predecessors for each
button and [wire up the matching construction](button_room.md).
The two outside memories need 1 + 2T and 2^(T+1) − 1 settings. With
21 settings the first desk can promise ten presses and the second
three. Claim 92d gives both the obstruction and a way to build the desk.

## What travels between problems?

[The alarm and the sealed pair](#the-bell-and-the-box) use one theorem
about two quantities. Spending more room today can reduce the risk of
losing a distinction. Add up the room spent and the loss the final
test can tolerate. At fixed noise and accuracy the two restrictions
together give order n/ln n steps in both jobs. The proof also gives
one schedule that achieves that order in both.

[The fresh-wire problem](collective_rate.md#which-shared-theorem-is-doing-the-work)
uses that theorem a third time. Each step now spans several deliveries.
An older delivery helps less. Counting the ages separately gives
[a ceiling of 2^95 steps](weak_rate.md#what-does-this-change-for-five-incoming-wires)
where the December draft estimated about 2^245. The same argument at
growing input width gives an upper rate matching the draft authors'
construction. The [exact question and comparison](weak_rate.md) are
under independent review requirements in ADVANCE. Each application
must derive its own loss inequality from the allowed operations.
The instruction toll alone specifies neither a noise channel nor a
temperature.

## What can we safely leave out?

I give you a photograph of the board. You hand me a slip with just a
few numbers. I throw the photograph away. Tomorrow someone asks whether
the calculation can be finished with six places. Did we just make a
mistake?

It depends on the question. A pair of fixed, independent lists of
loads can be scheduled from their hills. For a return trip to a
particular board, the same number of occupied places can hide a
different set of legal moves. The [photograph example](../../monograph/tree_labels.tex)
and the [scheduling proof](../../monograph/tree_plan.tex) give opposite
answers for specific reasons. This is the test for a useful synthesis.
What exactly may I discard, and what later decision can I still make?

## The two requirements for completion

These are additional requirements. The verification register controls their status. The register in
[PROJECT_INDEX.md](../../PROJECT_INDEX.md#tier-1) fixes their scope.

1. **SYNTHESIS.** State a common theorem before specializing it. Give
   the map from each of at least two distinct models to its objects,
   legal actions, observations, continuations, resource and return
   condition. Prove the maps preserve everything the deduction uses.
   Derive a nontrivial quantitative restriction in each model, including
   the cases where the shared restriction is tight or insufficient.
   Exhibit a pair that the weaker description confuses and a consequence
   it can no longer justify. Show exactly where the common theorem is
   used. Assuming the target inequalities separately and adding them
   up would leave the central work undone.
2. **BREAKTHROUGH.** Use that synthesis to settle a documented hard open
   problem or to make and confirm a discriminating new physical prediction.
   Show what changes for a calculation or experiment someone could run.
   Prove the mathematical claim in both editions and replay its formal
   verification. Establish the comparison separately under **ADVANCE**.
   An unsuccessful approach can close a subsidiary conjecture. It leaves
   this positive obligation open.

**ADVANCE** records the evidence for the second result. For a mathematical
resolution, preserve the original question and pinpoint its assumptions
in dated primary sources. Check subsequent work through the review date,
compare the strongest relevant results on identical terms, and include
an independent derivation or verification that can expose an error in the
comparison. A priority search can document what it found, never certify
that nobody else has had the idea. For a physical result, state competing
predictions, controls, uncertainties and a decision rule before collecting
data. Require a real observation that separates them, raw records and
independent replication. Report confounders and unsuccessful tests. Equal
predictions, missing observations and inconclusive measurements leave this
route open. No route can establish future influence by decree.

## First test of the connection

A penny on a spot stands for a stored intermediate answer. Reversible
pebbling asks when its inputs let us compute or undo it. Uncomputation
is how we free working space by undoing calculations. If two boards
receive the same short description and a later move distinguishes them,
we need to distinguish them in the description too. This is a reason
for abstraction refinement. Hiding a bit in a drawing costs no heat
by itself. Landauer's erasure bound concerns a physical reset under
specified conditions.

The existing [reserve proof](RoomBudget.v) gives an exact starting
point. An allowance must cover the cost of stopping now. It must also
cover every legal next step plus the allowance after it. Repeated
substitution covers any finite route. Conversely if route costs from
each state are bounded above, take their least upper bound. Every route
from a successor can be prefixed by the step to it, so these bounds
satisfy the local rule and are the least possible. This settles the
accounting rule. It does not tell us the loss forced on any given step.

In a sealed quantum memory the distinction to keep is whether a stored
half of an entangled pair can still pass the final joint test. The
[current proof](../papers/sealed_dephasing.tex) charges each independent
phase-noise layer against the finite entropy allowance. The term for
stopping keeps the last layer honest. The [two-sided result](#matching-lifetimes) goes further
by tracking the decline of a second quantity. Compare the linear
ceiling with n divided by log n at the same fixed noise and target
fidelity. Their ratio grows without bound. The literature comparison
and the independent review remain open.

A useful attack is to price the loss of recoverability **over a whole
run**. For example, move a candidate decoder back one step by composing
it with that step. The best attainable success probability before the
step cannot be lower than after it. Its successive drops therefore sum
to at most the initial success minus the required final success.
A lower bound on each drop in terms of that step's entropy expense
would couple two finite budgets. The final test repeated on the same
state is a single observation. Treating it as independent evidence of
a new failure at every step would give a spurious improvement. Any
proposed one-step bound must survive redundant encodings, mixed states
and changes of basis. No such bound is assumed here.

The [phase-orbit draft](phase_orbits.md) tries a different measure of
recoverability, the negative mass of a partially transposed state. It
derives a loss estimate for a restricted class by moving a classical
binary-noise argument onto quantum spectral projections. Its example
on two memory qubits explains why the common basis cannot be assumed.
The restricted result and unrestricted lifetime are separate targets.

## The bell and the box

The comparison (*) and the two-budget argument apply to two jobs
that even count mistakes differently. The [last two pages of the
shared proof](../../monograph/phase_lifetime.tex) give the card
experiment and the calculation. The [joint theorem](Clocks.lean)
chooses **one schedule** before running either job.

Fix independent sign error probability 0 < p < 1/2 and 0 < δ < 1/2.
Write K for [the price in the comparison](Uniform.lean). Use natural
entropy units. At a single step choose a state A, the mirrors, and
one binary test. E uses fair coins and N uses chance p. Use the same
test after both. Write r and q for their respective yes chances and
C for the entropy gain of the full wash. For r positive,

    r ln(1/q) − ln 2 ≤ D(EA ∥ NA) ≤ K C.

The first comparison follows by reading the bit, bounding binary
entropy by ln 2 and omitting the nonnegative surprise of no. The
second is the [asymmetric comparison](#the-reverse-comparison).
It is essential that K be independent of dimension. Suppose the
resulting minimum loss on step i is a exp(−b uᵢ), where uᵢ is room
spent, with a,b positive. If these losses sum to at most 1/2, then

    T ln(2aT) ≤ b Σ uᵢ.

Average the convex exponential on T positive steps, multiply by T
and take logarithms. [TwoBudgets.logarithmic](TwoBudgets.lean)
uses its tangent inequality instead. The work in the application
is to derive the loss from the same mirror comparison in both
models and to show what pays for it. Neither program supplies a
minimum loss or a maximum duration as part of its input.

| What is available | [Alarm](Alarm.lean) | [Sealed pair](Transfer.lean) |
| --- | --- | --- |
| State used for the comparison | Distribution of the starting card in the sign basis | Normalized retained parts of the partially transposed joint state, with the two signs separated |
| One action | Exchange the indicated digits | Reverse the signs on the indicated memory wires in both blocks |
| Fair test | Chance of ringing on a uniform replacement is at least 1/2 | Wrong-sign weight after washing is at least δ/2 before dividing by the retained weight w |
| What happens next | Same randomized rule on the final word. No slip, original card or earlier readout | Same wrong-sign test for either channel. The controller sees neither the test nor the sign block. Later local operations cannot recover lost negative mass |
| Room spent | uᵢ is entropy shortage of the fresh card. Total at most n ln 2 | uᵢ is joint entropy increase over noise and control. Total at most (n+1) ln 2 |
| Loss | Probability of a false alarm, added across checks | Drop in negative mass, added along the run |
| Required finish | Expected total false alarms ≤ 1/2−δ if there were no replacements. No work register promised back | Local decoder returns one half for a Bell test with probability ≥ 1/2+δ. All unused qubits and voting notes stay inside until decoding |

In the first column r ≥ 1/2 gives a = 1/4 and b = 2K. The clocks
may use different widths and different randomized readers on every
day. They are fixed in advance. The total is the expectation of a
count. It is not the probability of at least one alarm. The argument
requires only each day's marginal law and the absence of side
information at the reader.

In the second column the price of the retained parts is proved in
[Charge.paid](Charge.lean). The comparison gives the loss in
[Joined.payment](Joined.lean), with its local premises discharged in
[Transfer.spill](Transfer.lean). Write B = 32K/δ². Use
a = (δ/2) exp(−(B+4/δ) ln 2) and b = B/(4p(1−p)).
Indeed the [staircase](Site.lean) and the unital control give
uᵢ ≥ 4p(1−p) times the incoming coherence. The decision to label
two retained parts is a device for performing the comparison. There
is no free copy of those labels for the decoder.

The same bound gives order at most n/ln n in both columns. For the
other direction [Schedule.same and Schedule.both](Schedule.lean)
use one odd length l with T = floor(n/l). Every card starts at zero.
The bell rings for a strict majority of ones. Exactly half of fair
replacements ring by complementation. Its false alarm chance equals
the bad-vote probability on the l active wires. The tail calculation
makes their sum at most 1/2−δ. The cards consume Tl ln 2 and the
quantum run fits in 1+T(l−1) wires. The old notes remain inside.
Thus one choice attains the common order. This says nothing about
equality of the two exact optimum times.

### A schedule you can check by hand

Take p = 1/10, n = 100, l = 5, T = 20. The probability of three,
four or five flips is (10·81 + 5·9 + 1)/100000 = 107/12500. Twenty
cards use 100 known digits and give 107/625 expected false alarms.
The box needs 81 wires. It passes with probability at least
1−107/625. Both meet the target at δ = 3/10.

The converse direction fails at δ = 34/100 for this very schedule.
The bell exceeds 16/100. The box still passes. Each bad vote reverses
the logical sign. The parity of the independent bad votes decides
the final test. Subtracting the odd probability from the even one
gives (1−2·107/12500)²⁰ by multiplication. The even probability is
therefore between 0.85398 and 0.85399. The [exact check](../../tests/test_alarm_schedule.py)
enumerates single-block outcomes and independently sums even counts.

### Where the connection stops

Keeping only the fair output would identify the first two rows of
the card table, losing the shortage. Giving the reader the flip list
invalidates the alarm bound. On the quantum side correlated flips
can preserve a whole code. Permitting new zeros breaks the finite
entropy allowance. These are tests of the allowed continuations and
returned room that enter [FRAME](RoomBudget.v). None equates a chosen
integer toll with a natural unit of entropy. In particular the
axioms for a kept reading alone do not imply the noise law.

The alarm problem is defined here to expose the comparison. It is
not offered as a previously open problem. Whether the memory result
resolves one is a separate mathematical and historical question.

## The reverse comparison

Suppose the only number I have is how often a test says yes after
every coin has been made perfectly fair. Can I put a floor under its
chance of saying yes when the coins are biased? The [draft shared by
both editions](../../monograph/phase_lifetime.tex) gives a quantitative
answer. The old linear lifetime estimate only followed the increase
in disorder. It left open how much of the pair could be lost at each
step. Here a yes will mean that some of the pair was lost.

Take a finite state table A, classical or quantum, of trace one.
Each mirror is a self-adjoint unitary. Independently apply each
mirror with chance p to get N, or with chance one half to get E.
Require commuting mirrors and fix 0 < p < 1/2. Unaffected labels can
be carried along. Let C be the entropy gained in going from A to EA,
in natural units. For any later yes-or-no test, write r for the chance
of yes on EA and q for that chance on NA. The common estimate is

    r ln(1/q) − ln 2 ≤ D(EA ∥ NA) ≤ K(p) C.

Read the left side by continuity at r = q = 0. The right side uses
the asymmetric comparison in the draft. Washing both sides by the
same amount only proves a different inequality. Its proof charges
each partially biased choice to the corresponding full wash. Reading
one bit of the result costs at most the original comparison by data
processing. Any common subsequent channel followed by a test is
allowed, since together they still give one test on the original
output. No observer gets the flip list.

### A test on strings

Use diagonal tables indexed by binary strings. Exchanging the two
values at a coordinate is exactly a mirror. Conjugation permutes the
probabilities, composition adds the chosen mask modulo two, and fair
independent masks give the uniform law U. C is then the shortage of
entropy from uniform. Further randomized operations on the strings
followed by reporting membership are a stochastic test. There is no
workspace to return. Success means landing in the requested set.
Whenever U gives it at least half the mass, q is at least
exp(−2K C)/4.

If I keep only the washed law I cannot tell a uniformly drawn string
from a string that started all zeros. With odd length n ask whether
most digits are one. The first chance after noise is exactly one half.
The second is at most (2√(p(1−p)))^n. Indeed, for j flips, the variable
((1−p)/p)^(j−n/2) exceeds one on that event, and its mean is the
displayed product. Here C = n ln 2. Thus an exponential penalty in C
really is necessary, even for one fixed test at each length. The
constant in the exponent is still loose.

#### Which record went home?

The [card and slip calculation in both editions](../../monograph/phase_lifetime.tex)
uses the same comparison that bounds the loss of the pair. Here is
the map, including the information available after the action.

* [Mask](Mask.lean) represents a word by the locations of its ones.
  A slip names a permutation and is its own inverse. Independent
  tosses weight the slips. The probability of each finished word is
  the sum over slips of the probability of that slip times the
  probability of the unique starting word it would take there.
* [Alphabet](Alphabet.lean) writes the distribution as a mixture of
  orthogonal sign strings. Entry by entry, acting by each slip and
  then averaging agrees with one phase layer. Reading in the sign basis
  returns the exact word distribution. The single reference label is
  empty of information. The map needs no copy of the start.
* [Shortage](Shortage.lean) uses the inverse change of basis to preserve
  relative entropy in both directions. A fair wash is uniform, so
  the same C in the comparison is the classical shortage, even when
  some words have probability zero.
* [Watch](Watch.lean) implements any final randomized yes probability
  as a diagonal measurement. [Words.event](Words.lean) applies the
  comparison. Further steps based on the word and independent
  randomness reduce to such a test by conditioning on the word.
  Use the same continuation after both channels.
* [Rivals](Rivals.lean) proves the majority separation for every odd
  length. [Leak](Leak.lean) and [Record](Record.lean) evaluate two
  readers of the same joint distribution. For uniform input every
  card-only rule gives identical probabilities on the two channels.
  If the reader sees which digits changed, the quarter guarantee
  can already fail on three digits. The exact 28/1000 is checked by
  [enumerating the joint outcomes](../../tests/test_card_record.py).
  The slip is extra information. In the quantum problem access to the
  slip would even allow undoing all the sign flips.

Run the replay below with `--cards` for this derivation. It uses
the same `Uniform.one` and `Events.phases` as the pair. The shortage
is measured in natural entropy units. Identifying this cost with an
instruction price, a bit erased or heat would need a separate law.

### A test on the two parts of a pair

Use phase mirrors on the memory. A is now the normalized direct sum
of the two retained sign parts J in the draft. The signs are labels
for the proof. They supply no extra wire to the controller. Each
mirror acts on both blocks, commuting with swapping the safe indices.
Full washing makes the partial transpose positive. The test asks
whether the first part went into the negative eigenspace after noise,
or the second into its complement. The same projection must be used
on both the washed and the noisy inputs. Its weighted yes chance
after washing is at least δ/2. Its weighted yes chance after noise is
at most the actual drop in negative mass. Truncation and the binary
mixture argument pay for the test state from the original coherence.
These three facts let the string bound's underlying comparison force
a loss even when no common basis exists.

Only the memory can be controlled. Its uniform state must be preserved
between noise layers. The final decoder must return a qubit whose
joint Bell test with the safe passes with probability at least 1/2 + δ.
Unused wires and all syndrome notes stay inside the n wires through
the run. The return condition bounds the total loss. The entropy
ceiling bounds the sum of the coherence charges. Together they give
the proposed n/ln n order. The matching construction uses the same
majority tail as the string example.

Knowing the single-wire flip chances alone would make this deduction
false. Flip both wires together with chance p and neither otherwise.
The two codewords 00 and 11 get exactly the same sign, so every
superposition and its ties to the safe survive indefinitely. The
corresponding fair wash also preserves that pair. The common
comparison still holds for this one mirror. The step that fails is
positivity of the fully washed partial transpose. This locates the
need for independent noise in the physical application.

### Supporting results

[Lean](TwoBudgets.lean) checks six deductions conditional on the
indicated inequalities. [Majority](Majority.lean) checks the reversible
pairing of words with vote and note, the identical note on complementary
inputs, the number of labels, normalization and the failure tail. For
b = 2√(p(1−p)), it uses the sufficient odd length
2⌈ln n/(−ln b)⌉ + 1. Put R = 2/(−ln b) + 3 and ε = 1/2 − δ.
Once ln n ≥ max(1, −ln ε) and √n ≥ 2R, complete blocks give at least
n/(2R ln n) votes with the sum of their error bounds at most ε.

[Vote](Vote.lean) gives the coordinates of the sign basis and proves
orthogonality by multiplying the two-term sums at the individual
sites. The sum over fixed flip patterns is exactly the action of the
book's phase channel on each entry, including the entries joining
different reference labels. For any one pattern, decoding the two
encoded directions gives the same note. The proof follows an arbitrary
pair of complex amplitudes for each reference label, so it checks what
happens to a superposition. The weight of patterns that interchange
the logical directions is precisely the failure sum in Majority.

### What fits in the sealed box

The question in PHASE-CODE is about the *attainable* lifetime.
The following is the lower half of 91d. It supplies no upper bound.

* Given an odd vote length l and T ≥ 1, **1 + T(l−1)** wires suffice.
  If q is the probability that more than half of l independent coins
  flip, the final Bell overlap is at least 1−Tq. A negative lower
  bound is harmless. The argument works for l = 1 with no reserve.
* At fixed 0 < p < 1/2 and 1/2 < F < 1, there are constants c > 0
  and N such that every n ≥ N admits at least c n/ln n ticks at
  overlap ≥ F, allowing only unitary controls on the n wires between
  ticks. Write F = 1/2 + δ. The formal statement even permits δ ≤ 0.

The [printed argument](../../monograph/phase_lifetime.tex) is shared
by both editions. [Attain.readback](Attain.lean) states the conclusion
directly with the original [run, pair and decoder](../../monograph/checks/lean/ThieleBook/SealedMemory.lean).
The pair is prepared before encoding. No control has the reference as
an input. The encoder and decoder are local channels. Every intermediate
control is both unitary and unital. The only discard is at readout.

#### Following one bad wire

Suppose the middle voter of three flips. For an all-plus input we
see plus, minus, plus. For an all-minus input we see minus, plus,
minus. Both results put “middle” in the notebook. If instead we
wrote down which *sign* was in the middle, the note could distinguish
the two logical inputs. A later observer reading the answer alone
could lose their interference. The minority positions avoid that.

[Bank](Bank.lean) puts the amplitudes of [Vote](Vote.lean) in the
columns of one square matrix, indexed by the answer, minority set and
old notes. Its two Gram identities cover the whole space. The two
coordinates of the logical qubit in this calculation label the two
signs. Calling them 0 and 1 instead of plus and minus amounts to
a fixed basis change on the logical input and the inverse change at
return. A mistaken majority exchanges the coordinates. In the ordinary
basis this exchange of plus and minus is a sign flip.

[Move](Move.lean) changes to these coordinates, permutes the slots
and changes back. The inverse exists even for a used slot. Correct
re-encoding needs that particular slot blank. [Store](Store.lean)
labels the reserve by T−1 notes and any unused wires. The label of
the initial reserve can be all zeros. Swapping in order leaves every
later slot blank. The last note can stay among the l voting wires
until the decoder reads the answer. The count is therefore
l + (T−1)(l−1). This is a sufficient size for this construction.

[Round](Round.lean) follows every entry of the joint density matrix.
The reserve indices on its two sides coincide on each branch, so
every reserve factor in the noise multiplier equals one. The channel
is a weighted sum of fixed patterns on the voting wires. The score
of any subsequent decoding is the same weighted sum of the scores.
This calculation does not ask the controller to observe the pattern.

[Guarantee](Guarantee.lean) works backwards from the final test. With
k votes still to come a correct vote preserves the induction guarantee
1−kq. On a wrong vote the score is at least zero, hence at least
1−kq−1. Averaging gives 1−(k+1)q. This argument applies even when
the induction guarantee is negative. The last correct vote returns
the original pair exactly. [Attain](Attain.lean) uses the finite
guarantee with T = ⌊n/l⌋ and the length estimate above. The inequality
1+T(l−1) ≤ Tl shows that the code fits even with that conservative
choice of T. The existence of N follows by making ln n and √n exceed
their fixed thresholds.

The [numerical cross-check](../../tests/test_phase_lifetime.py)
also simulates the full ordinary-basis density matrix. It checks the
odd-parity error probability, which credits cancellations omitted
from the lower bound. Two votes on three wires each fit into five,
and three votes fit into seven. Tests include p = 0 and p = 1/2.
Those rates are outside the asymptotic claim.

### What was thrown away?

The difficulty in PHASE-CUT is that two observers can agree on every
probability for the sealed box and still disagree on what happened
to its ties with the safe. We keep two labelled parts of the table
after swapping the safe indices. We have to pay for *both* from
the room in the original box. We choose them before we know which
measurement will ask the question.

Here is the link from the [printed calculation](../../monograph/phase_lifetime.tex)
to the linear equations used in Lean. Write X for the partially
transposed table and W for the box marginal repeated down two
diagonal blocks. On the safe let Z change the sign of the second
entry and let F exchange the two entries. Block multiplication gives

    W − X = (ZF) ρ (ZF)†
    W + X = ρ + ZρZ† + FρF†.

Thus both sides are positive and Tr W = 2.
[Margin](Margin.lean) checks this with either naming of the two
safe states. The minus sign in ZF does the same job as the imaginary
units in the book. A common phase cancels upon conjugation.

Take D to be either sign part, a = 4/δ and M = D + aW. Solve
KM = D. This is possible even when M has zero eigenvalues. Every
vector killed by M is killed by D since 0 ≤ D ≤ M. Invert the
positive eigenvalues and put zero on the rest, then multiply on
the left by D. Keep J = D − KMK†. Expanding gives

    J      = (I−K)D(I−K)† + K(aW)K†
    aW − J = (I−K)M(I−K)†.

These are sums of positive tables, and D − J is positive too.
This is the same J as on the page. On the support of W put
B = √D and H = I + B(aW)⁻¹B. Since M(aW)⁻¹B = BH,
we have KBH = D(aW)⁻¹B = B(H−I). Hence
J = (I−K)D = B H⁻¹ B. All terms vanish on the missing
directions since the two sign parts kill the kernel of W.

For a direct check of the discarded amount, let P project onto
the chosen side and use Y = X or −X so that PY = D = YP.
Assign the zero space to the positive side. Add the positive tables

    (P−aK)(W+Y)(P−aK)† + (P+aK)(W−Y)(P+aK)†
        = 2[PWP − a(D−J) − aKDK†].

The equality uses KM = D = MK†. Thus a(D−J) ≤ PWP.
The projections are complementary, so cyclically moving the last P
to the front of each trace gives a combined loss at most
Tr W/a = δ/2. [Parallel](Parallel.lean) and [Cut](Cut.lean)
check the matrix argument, without asking that W commute with X.

Place the two retained parts on separate diagonal blocks and call
their total trace w. The [label calculation](Labels.lean) normalizes
this table to a state L. At the mass levels in the proof we have
0 < w ≤ 2. The [channel](Fresh.lean) which discards the safe and
adds two fair bits produces G = (W ⊕ W)/4. Washing the box before
or after this channel has the same effect, entry by entry.
Data processing therefore gives C(G) ≤ C(ρ).

We have wL ≤ 4aG. Take p = w/(4a), so 0 < p < 1, and write
G = pL + (1−p)R by taking the normalized remainder. Expanding the
two logarithms in each relative entropy gives

    S(G) − p S(L) − (1−p) S(R) = p D(L‖G) + (1−p) D(R‖G).

The right side is nonnegative. Each relative entropy is at most
the negative logarithm of its weight by the operator bound on the
page. Thus the right side is at most ln 2. Repeat the lower estimate
after washing. Subtract and discard the nonnegative contribution
(1−p) C(R). This gives w C(L) ≤ 4a(C(ρ) + ln 2).
[Blend](Blend.lean) carries out the two comparisons using only
the established operator estimate and entropy identities.
[Charge](Charge.lean) proves the exact premise of the joined
calculation and substitutes it in the lifetime estimate. The result
still requires both one-site inequalities below.

### How the ceiling uses the two estimates

[Spill](Spill.lean) uses finite Hermitian matrices. It constructs the
negative spectral projection, proves (5) and monotonicity for positive
trace-preserving linear maps, and bounds the effect of removing part
of each sign. Its final estimate converts a test score into a lower
bound on negative mass when the test operator lies between minus and
plus half the identity. The test gives a bound on what can
be decoded. Equality with the best decoder is unnecessary.

[PairTest](PairTest.lean) now proves these order bounds for the
transposed Bell projector by squaring the swap divided by two. It
starts with the exact negative mass of the pair, transports the
transpose through local channels, and proves positivity after a full
wash. The measured overlap at the end bounds the mass from below at
every earlier tick. This is why the same before-and-after comparison
can be used even if the controller changes from one tick to the next.

[Events](Events.lean) telescopes a one-site comparison through the
actual phase channels and proves the measured binary event estimate,
including the zero-probability cases. [Labels](Labels.lean) joins the
retained parts in two diagonal blocks, normalizes them and constructs
one binary measurement. Noise acts inside each block. The same test
therefore reads the two wrong-sign weights for either noise setting.
[Joined](Joined.lean) then
proves a conditional ceiling for arbitrary local encoding and decoding
and unital intermediate controls. The finite inequality is
T ln(2AT) ≤ slope · (n+1). The constants are given in that file.
[Charge.upper](Charge.lean) supplies both the retained parts and the
one-site entropy estimate. [Uniform.one](Uniform.lean) supplies
`Events.One` with K fixed before choosing the dimension, label or
either state. A different K for each n would give a finite estimate
without the claimed order.

### How much of one bit survives?

[The first staircase in both editions](../../monograph/dephasing_resolvent.tex)
bounds how much coherence survives a phase flip. It uses two mirror images
of one table. MIRROR asks about a second table as well. The direction of
the comparison matters. Here is where the proofs overlap.

Put K = M⁻¹ and D = M + zV for Hermitian M and V with positive definite
endpoints M ± V and 0 ≤ z ≤ 1. Twice using the inverse identity gives

    D⁻¹ = K − z K V K + z² K V D⁻¹ V K.

Multiply through by D, or substitute D⁻¹ = K − z D⁻¹ V K into
D⁻¹ = K − z K V D⁻¹. Add the line for −z. The middle terms cancel.
Both inside inverses are bounded together by their sum at the endpoints,
by convexity of inversion with weights (1±z)/2. Multiplying the difference
on the left by KV and on the right by its adjoint VK preserves the order.
This proves the square bound for the excess over 2K, before taking a
trace. [Bend.scale](Bend.lean) checks that calculation. Add rI to M.
Integration up to a common cutoff followed by the limit gives
[Arc.arc](Arc.lean), the paired matrix logarithm estimate.

For entropy, each direction contributes a constant term in
D(D+rI)⁻¹ = I − r(D+rI)⁻¹. The constants cancel between the two ends
and two copies of the middle. What remains is r times the trace of
the same inverse excess. [Shape.dial](Shape.lean) integrates that
inequality. [Edge.dial](Edge.lean) removes a common positive shift by
continuity of x ln x at zero in the finite eigenvalue sums. The log
alone need never be evaluated by continuity at zero.

[Site](Site.lean) takes M to be the completely washed table and V the
difference from the input. A sign change exchanges the endpoints
without changing entropy. For negative z it swaps the two contributions.
Taking z = 1−2p gives the desired factor (1−2p)². [Linked](Linked.lean)
uses the result for the sealed run, the enlarged box and the final
wash reserve. Simulating an actual succession of resets inside that
larger box is a separate proof obligation.

### Checking the reverse comparison with two settings

A way to check (1) without evaluating the derivative of a matrix
logarithm is to use the dial twice. Keep the notation of the
[printed proof](../../monograph/phase_lifetime.tex). Choose 0 < t ≤ u,
where u = g/4. Write

    L_t = (log B_t − log B_{−t}) / (2t)
    H_z = log M + z L_t − log B_z.

Take u ≤ z ≤ s. At t the error is positive semidefinite by concavity
of the logarithm at the midpoint of B_t and B_{−t}. By concavity again,
log B_t is at least (1−t/z) log M + (t/z) log B_z. So H_t ≤ (t/z) H_z.
This proves positivity at both settings where we need it. We make
no such assertion for z smaller than t.

Since (1−t)M ≤ B_{±t} ≤ (1+t)M, monotonicity of log gives

    2t L_t ≤ (ln(1+t) − ln(1−t)) I ≤ 2t/(1−t) I.

Use ln x ≤ x−1 on 1+t and on 1/(1−t) for the second inequality.
Also B_s ≥ (1−s)M. Thus H_s ≤ b(t) I where
b(t) = s/(1−t) − ln(1−s). This bounds the yes-or-no test.

The reflection interchanges the two readings in L_t, so the washed
state R reads exactly zero on it. Hence f(z) = Tr R H_z is independent
of t. Its value is half the trace against R of the paired log gap.
Apply the square bound to the endpoints M ± sV with dial z/s.
This gives s² f(z) ≤ z² f(s), including at d even if d < t.
The two receipts in (3) and (4) now go through with b(t) in place of b.
Only the scalar price still depends on t. Let t decrease to zero to
recover the printed K without any limit of matrix derivatives.

[Secant](Secant.lean) checks the matrix bounds. [Squeeze](Squeeze.lean)
checks the mean and the real limit. [Dial](Dial.lean) identifies the
two phase settings and proves the reflection identity by applying data
processing in both directions. [Tilt](Tilt.lean) proves the binary
inequality before (4), including outcomes of probability zero.
[Compare.first and Compare.both](Compare.lean) check the two
data-processing steps. [Probe](Probe.lean) takes the very same positive
error matrix, divides it by b(t) and constructs the binary measurement.
[Positive.step](Positive.lean) combines the inequalities for any first
input and a strictly positive second input. For this step the positivity
of its reflection is supplied explicitly too.

[Both editions](../../monograph/phase_lifetime.tex) regularize both inputs.
The [Lean proof](Smooth.lean) can leave the first one alone. Mix the
second state B with a fraction t of the uniform state. The result B′
and its reflection have strictly positive weights. Since B ≤ B′/(1−t),
the incoming relative entropy rises by at most ln(1/(1−t)). This tends
to zero. The comparison on the output side is lower semicontinuous
as the second state varies. If its value at the limit were too large,
choose a number strictly between the proposed bound and that value.
For all sufficiently small t the output would exceed this number while
the bound would be smaller. This contradicts the positive case even
if the limiting comparison were infinite.

[Uniform.one](Uniform.lean) therefore accepts any two inputs with
finite incoming comparison. For a general self-adjoint involution,
choose a basis of its two sign spaces. In these coordinates the label
is the Boolean sign at each index. The one-site statement in Lean uses
these coordinates. The memory application already has them. Iterating
over the sites uses [Events.telescope](Events.lean).

### When the mirrors need different coordinates

[Axes](Axes.lean) diagonalizes each Hermitian involution in turn.
Squaring it forces each diagonal entry to be 1 or −1. Entropy and
relative entropy survive the two inverse changes of basis by data
processing in both directions. [Reflect](Reflect.lean) verifies the
actual law Y = (1−p)X + p UXU and constructs an output for each
input. The right side fixes every matrix entry, so choosing such an
output introduces no freedom. [Series.one](Series.lean) transports
(1) back to the original state. The list in that file acts from the
right. The repeated estimate in terms of the **entropy increase**
uses no common basis.

To replace the increase with D(A ∥ EA) we use commuting reflections.
Each full wash leaves the result fixed by its reflection. Each later
commuting wash preserves that fact. The logarithm of the final table
is therefore also fixed, and testing against it gives the same trace
at each step. The kernel can only shrink along the way because each
wash includes half the input. [Fixed](Fixed.lean) proves these local
facts. [Cost.bound](Cost.lean) gives the result for any finite list,
including the empty list and singular states.

Here is a [failure case](../../tests/test_card_record.py) for forgetting
this distinction. Start at the first of three positions. Average with
the swap of the first two, then average with the swap of the last
two. The final probabilities are 1/2, 1/4, 1/4. In bits the entropy
gained is 3/2 while the relative entropy from the start to that finish
is 1. Reversing the order gives 1/2, 1/2, 0. This is a counterexample
to the identity. It makes no claim about the best possible inequality
for noncommuting mirrors.

### Matching lifetimes

Choose a phase flip probability p strictly between 0 and 1/2. Choose
a required chance 1/2 + δ of passing the joint Bell test, with
0 < δ < 1/2. Hold both choices fixed as the memory grows.

[Lifetime.sealed](Lifetime.lean) states both bounds using the original
encoding, run, return channel and measurement. It chooses positive
constants c and C and a threshold N **before** choosing the number n
of memory qubits. For every n ≥ N the following two statements hold.

* There is a unitary control sequence and a successful storage time
  of at least c n/ln n. The encoder and decoder act on the box alone.
* For every encoder, control sequence preserving the uniform state,
  decoder and time T, passing with the required chance implies
  T ≤ C n/ln n. This includes the unitary case.

The upper bound counts each drop of negative mass just once. The
lower bound keeps all old notes inside the memory. A decoder is
free to discard the notes at the end. New blank qubits during the
run, dependence between the flips, and targets that change with n
are outside this statement. The constants need not agree. The result
settles an order of growth in the model and gives no exact optimum
for a particular memory. A separate comparison must establish what
was known for this exact model.

### Replay

Run `lake build ThieleBook.LastLayer` in `monograph/checks/lean`, then
`python3 research/frame/check_two_budgets.py` at the project root.
The script rebuilds the research modules in dependency order. Add
`--construction` for the sealed majority construction, `--site` for
the entropy estimate and its three applications, or `--retained`
for the retained parts and the conditional ceiling.
Use `--mirror` for the one-site estimate in sign coordinates,
`--bridge` for arbitrary mirrors, the card and the quantum loss,
and `--synthesis` for both time bounds and the common schedule.
Omitting the switches checks the original sealed lifetime theorem.
The replay checks the exact assumption output for each named theorem.
The final statement in the original notation has its own guarded
assumption report. The upstream quantum library contains unfinished
lemmas. Any dependency on those placeholders would fail these checks.
[Numerical tests](../../tests/test_phase_lifetime.py)
exercise the matrix steps on finite examples. Recheck the
operator proof, the earlier staircase, the primary problem statement in
[Quantum Refrigerator](https://arxiv.org/abs/1301.1995), and subsequent
bounds for the same controls. In particular compare reverse
hypercontractivity results for binary noise and quantum channels,
including their reference assumptions and their fixed states.
The December 14 request for the original paper returned HTTP 403.
The public Crossref query also returned HTTP 403. These failed
requests supply no information about priority. Neither the mathematical
synthesis nor a clean local replay can substitute for ADVANCE or
BREAKTHROUGH.
