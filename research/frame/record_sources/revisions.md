# What can the last change tell us?

Claim 63b concerns Boolean answers. Fix the input before asking for a
limit. Every guess is available in finite time. The time when all later
guesses agree can depend on the input, with no computable upper bound.

Run `python research/frame/record_sources/revisions.py --online` to compare
the seven complete files with [the pinned passages](revisions.json) and
check [the Lean proof](../Revisions.lean). Omit `--online` for local replay.
The two external Lean files are sources read for their definitions and
theorem statements. Only the local file is compiled in this check.

## The stopping service

Patey's *Limit computability*, lines 16, 28–41 and 191, gives the two
directions and the historical attribution to Shoenfield, Gold and Putnam.
His *Turing jump*, lines 26 and 32–39, distinguishes asking about an
arbitrary program and input from asking about a program on its own index.
The latter question is a special case of the former. For the reverse
reduction, produce a program that ignores its input and runs the given
pair. The conversion works relative to the same lower oracle X. The next
jump is strictly stronger. By *Post's theorem*, lines 58–65, the sets
decidable at the first jump are exactly Δ⁰₂ relative to X. Compare
PaperLib's DeltaTwo, lines 332–335 and 439–440. Its Boolean function
takes stage first, where our marker takes input first.

* From a converging guesser, ask whether a search starting now ever
  finds a different bit. If yes, run to that change. There are finitely
  many changes, so eventually the answer is no.
* Conversely, approximate each queried halting answer by bounded simulation,
  always using the real lower oracle. On a given input, take the finitely
  many queries on the true terminating path. Eventually all positive
  answers have been seen and negatives stay negative. Lean's `transcript`
  takes the joint bound. Above that bound and the length of the true run,
  induction on the actual steps gives the same configuration at each step.
  A query outside this transcript cannot divert the simulation before its
  first divergence. This proves convergence even for adaptive questions.

A bell that always announced a correct final guess would decide halting
by waiting on the NO-to-YES card. For the literal question about a change
that has already occurred, start with NO, change to YES at tick one, then
show NO exactly when halting has been observed. This stream settles.
Its first change is its last exactly for a nonhalting run. See
`signal_settles` and `final_iff`. Neither argument bans announcing a
particular witnessed halt.

## Fixed allowances and arbitrary orders

Patey distinguishes a computable allowance depending on the input
(line 244) from a fixed allowance. PaperLib's MindChange counts adjacent
unequal pairs (line 71). Its finite levels start at false (lines 461–463).
The computably bounded version permits a free initial bit (480–482).
Prepending false costs at most one change. This preserves the union
over all finite allowances but can matter at an individual level.
Lines 1040 and 1058–1059 give strictness and a jump-computable set
outside even the computably bounded class.

Here is a direct diagonal check of the finite-level claim. Enumerate
partial Boolean guessers. On input e simulate the guesses of program e
on e. At stage s read the longest consecutive prefix of stages through s
completed within s steps each. Begin at false. Once the prefix begins
with false, follow the complement of its most recent value, clipping the
simulated sequence at its nth change. For n = 0 use only the initial
value. Missing or malformed guesses stop the prefix. The prefix grows
by extension, even for a partial program. Its clipped complement incurs
at most n changes after the initial switch. A valid n-change guesser on
its diagonal has unbounded prefix length and gives the opposite limit.
This proves strictness for every n without identifying any final stage.

For Chapter 17's strips, place in the order exactly the pairs (x,0) and
(x,t) where input x changed at tick t > 0. Compare inputs increasingly,
then stages decreasingly. Membership and comparison take finite time
for a total computable guesser. The marker is the most recent change,
or zero. It stays still or strictly descends. A stable guesser has only
finite strips, so an infinite descent could neither keep decreasing the
input number nor continue within one strip. For the converse take a
least visited marker on each input. No later revision is possible.
Lean checks both directions, transitivity and totality. The stabilization
times used to prove well-foundedness are absent from the update rule.
The order depends on the guesser. Its finite strips can have lengths
that no computable function of the input bounds.

## If a notation is required

An arbitrary computable presentation of a well-order and a path in
Kleene's O are different specifications. Here is a construction for the
latter as well. It uses the successor and limit clauses in Patey's
*Kleene's O*, lines 15–17 and 36–37, and the index fixed point of
*Fixed points*, lines 140–145. It is a paper argument.

Start with false by shifting the given approximation one stage. Let
B(0) be the notation for zero and set B(x+1) = L(x,0). For stage t
define L(x,t) as the limit notation for the following sequence. Write
S for notation successor. At argument n, look for the **first** change
u strictly after t and at most t+n.

* If none has appeared, return S iterated n+1 times on B(x).
* If u has appeared, return S iterated n+1 times on L(x,u).

These are effective codes. Given a proposed program index for the family
L, compile a program with x,t hardwired that performs the bounded test
and calls the proposed family only when the sequence is evaluated.
Return the numerical limit code for that program immediately. The
recursion theorem supplies a fixed point for this transformation.
Producing a code always terminates because it only writes a program.
Evaluating a sequence term needs at most one such family call.
Validity of the codes is a separate question.

Induct on x, and within x backwards on the finite number of changes
remaining after t. With no further change the sequence climbs above B(x)
by successors. Otherwise L(x,u) is already valid and above every finite
successor of B(x). Consequently the single switch in the sequence is
strictly upwards in the notation order and all later terms continue to
rise. Its limit is above L(x,u) and every finite successor of B(x).
This proves the induction, including validity of B(x+1). The increasing
computable sequence B(x) has its own limit notation a. Start each marker
at a. On a change at u replace it by L(x,u), holding it until the next
change. The first drop is below a and every subsequent drop is strict
by the induction. If the convention demands a marker strictly below a
from the beginning, start at L(x,0) instead. Conversely a strictly
descending sequence of valid notations would strictly decrease their
ordinals, which is impossible.

The review establishes the ledger's mathematical statement under both
budget conventions. It makes no priority claim. SOURCES still requires
the original page checks, including the Putnam quotation and the exact
Ershov citation through Bazhenov et al. Direct requests for arXiv
1601.04428 and 2107.10033 returned HTTP 403 on this run. The independent
proofs above do not authenticate those pages.
