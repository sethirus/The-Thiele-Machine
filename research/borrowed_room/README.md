# Ask for the borrowed memory back

Give a classical box two independent fair coins to inspect. It has one clean bit and a borrowed register of k independent fair bits, with k at least one. The box may read the register. A tester keeps a private reference copy. After the coins leave, at most k+1 bits of state survive inside the box. The tester chooses one of the two coins uniformly, asks for its value, and checks the entire returned register against the reference. The box has no access to the coins or the reference during the test. Any shared randomness is independent of the inputs and question.

Write s for the probability of a correct coin answer and e for the probability that the returned register differs anywhere from the original. With a return-error allowance e, the best attainable score is

    min(1, 3/4 + e/2).

**Counting proof.** Fix any random choices. Each surviving state supplies a guess for coin one and a guess for coin two. Give it a third guess for the whole borrowed word: choose the most likely original word conditional on that state. The question was chosen independently, so this guess has error at most e even if the actual return rule depends on the question. Together the guesses spell one complete input per state. There are twice as many equally likely complete inputs as states. At least half the time some guess is wrong. The two coin guesses contribute an expected 2(1-s) errors and the borrowed-word guess contributes at most e. Hence 2(1-s) + e is at least 1/2. Averaging over input-independent random choices preserves the bound.

**Attainment.** Keep the borrowed word intact and store the first coin in the clean bit. Guess heads if asked for the second. This scores 3/4 with zero return errors. Alternatively, put the second coin in one borrowed position, and return that position as it stands. Both coin answers are now right, but the returned word differs half the time. Time-sharing the two protocols on an input-independent public schedule gives every intermediate point. This construction permits ordinary classical overwrite.

**What a higher score witnesses.** Fix the two coins and the random choices. If every initial borrowed word still gives a distinct surviving state, at most one borrowed word for those coins can reach any given state. For both coin guesses to be right, the coins must equal the state's guessed pair. Thus at most one fully coin-correct input per state is possible, covering at most half the input triples. On the remaining inputs the random question succeeds at most half the time. So a score above 3/4 at the stated capacity forces two initially distinct borrowed words, for some fixed coin pair and random choices, to become indistinguishable inside the box. When each of the four coin pairs is equally likely and k=1, every collapsed pair creates at most one additional fully coin-correct input among eight. This gives s at most 3/4 plus one quarter of the fraction of coin pairs that collapse, averaged over the random choices. An unobserved extra wire can retain the original value, so locating a physical erasure or inferring heat would require additional evidence.

Run `python research/borrowed_room/check.py` from the repository root. It checks every deterministic four-state encoder for k=1 and optimizes all three replies by majority in each state. This is a classical one-round coding bound with an explicit return condition. Its relation to prior random access coding, lossy source coding and catalytic-space results needs a literature check before any claim of novelty.

## Quantum score with perfect return of a classical bit

Assume that only a four-dimensional quantum system survives the pause, with no prior entanglement or other input-dependent side information at the receiver. Encode the two coin bits on a qubit with Bloch vector (±1,0,±1)/√2, using the coin values to set the two signs. Measuring X or Z according to the question gives success (1+1/√2)/2 for either coin. Leave the borrowed classical bit untouched. At that score the classical return-error lower bound is 1/√2 − 1/2.

Here is the dimension check for optimality. Perfect return makes the two possible initial borrowed-bit values perfectly distinguishable, even for one fixed question. The supports of their encoded states are therefore orthogonal. If one support has dimension one, that sector conveys no coin information. Even with perfect answers in the other sector the uniform average is at most 3/4. Otherwise each support has dimension two, since the total dimension is four.

In a qubit sector let the two binary measurement observables have Bloch-vector parts u and v, each of length at most one. The identity parts cancel upon averaging the uniform coin signs. For each sign pair the best encoding aligns its Bloch vector with the signed sum of u and v. The score is therefore at most 1/2 + (|u+v|+|u−v|)/8. The parallelogram identity and Cauchy–Schwarz bound the numerator by 2√2, attained by perpendicular unit vectors. This proves the stated ceiling; shared input-independent randomness only averages strategies. The violation already works with a completely idle borrowed bit, so it detects the classical capacity assumption without demonstrating catalytic use.

[Borrowed-register tree proof, circuits and replay](and-tree.md)

## Replay for BORROW

In both editions [That's my shopping list](../../monograph/borrowed_word.tex)
gives another proof. It lets a single measurement return the guess and the
list together. In dimension at most twice the number of equally likely lists,
count a right guess as +1 and a wrong guess as −1. Cancel that score on a
wrong return. Pair opposite coin settings and bound their total by the
matrix inner product inequality. The resulting upper bound is
2s − 1 − e ≤ 1/√2. With perfect return this proves optimality even for many
borrowed classical bits. Tightness at intermediate quantum errors is unresolved.

Run `python research/borrowed_room/check_envelope.py` from the repository root.
The program rebuilds [the classical argument](Envelope.v), rechecks it in
the Coq kernel, exhausts the four-state encoders and elaborates
[the quantum argument](Envelope.lean) from source with the book's Lean version.
The list sizes in the classical count can be padded with unused settings.
At each fixed tail of the list the two strategies in the proof use exactly
the eight starts in `endpoints`. Input-independent randomization averages
the affine inequalities. Giving the decoder a separate copy of the list
would let it devote both available bits to the coins when k = 1. That
changes the experiment.

The two-to-one qubit code is a standard random access code. There is no
priority claim here for either the code or the return bounds. Comparing
the exact hypotheses with prior work remains part of SOURCES.
