# Review of the memory, motion and register statements

The claim numbers below refer to the proof map. The printed labels refer to the mathematical edition.
The register binds both editions and the checks, including their prerequisite replays.
Source attributions below follow the edition's Sources notes. A fresh inspection of the
external editions and priority is still due under SOURCES. In particular these checks
provide no independent laboratory observation.

## Average heat and the settings of a bit

**73, landauer.** For a Gibbs bath at positive temperature, initially independent
of the memory, write H for entropy in nats. At the finish subadditivity and
nondecrease of joint entropy under the permitted step give
H(B') − H(B) ≥ H(M) − H(M'). An independent driver returned with its
own entropy unchanged cancels from this calculation, even if it leaves correlated.
Expanding the relative entropy of B' against the initial Gibbs law gives
Q/(kT) − (H(B') − H(B)) ≥ 0. Q measures heat into the bath.
This is the scope of the comparison to Reeb and Wolf, Theorem 3 and Proposition 5.
The thermal-floor replay and 73b–d check the hypotheses including the spectral
transition and the change of units. For the fair symmetric bit the limiting
difference is ln 2. A finite full-support bath and a step preserving the uniform
law cannot perform an exact reduction of occupied support with the same bath
and returned driver. Count positive slots before and after. For arbitrarily
good resets take the limit of the lower bound by continuity of x ln x at zero
(HeatTransfer.heat_limit). This does not assert attainability. The swap tests
use unequal Gibbs weights with increasing gap. The gap and actual heat can grow
while the bound approaches ln 2.

**73e, 78.** The physical premise enters at the identification of the counted
entropy with physical entropy, the preparation with the Gibbs law, and the
assignment of the energy change to heat. The chapter explicitly takes that side
of Earman and Norton's dilemma (Part II, introduction, and Norton's discussion
of the sound horn). Even a fair register with a many-to-one logical map gives
no bath inequality without a physical model. The zero-energy trials below
test that distinction. These two rows record a choice of premises.

**73f.** In a memory with one microstate labelled zero and three labelled
one, prepare a fair label uniform within each setting. H starts at
ln 2 + (ln 3)/2. A final distribution uniform on the three one states
has H = ln 3. The drop is ln 2 − (ln 3)/2, strictly between zero and ln 2.
A sequence approaching that distribution has the same limiting drop.
This illustrates the unequal-well issue attributed to Maroney and Gavrilov
and Bechhoefer without assuming a physical protocol for exact reset.

**floor-conditions.** The check enumerates the full carrier for each map,
then restricts to its preparation. With degenerate levels Q is zero. An
unconditional reset fails to preserve uniformity. A swap spends a pure
nonthermal bath spin. A controlled flip consumes an initial copy correlation.
A swap with an extra blank spends the driver. When the driver copies the bath,
interchange (1,b,b) with (0,1−b,b) for each b. Those pairs are disjoint
and cover exactly the moved states. Finally d = m XOR b is independent
of either fair bit separately. The permutation m ← m XOR b XOR d
resets every supported start. These are classical counterexamples. Vaccaro
and Barnett's spin resource and del Rio et al.'s quantum side information
are separate comparisons. For the negative-temperature swap set kT = −1.
At gap ln 3 the bath starts with weights 1 and 3. Heat is −(ln 3)/4
and falls strictly below minus the memory entropy drop. Multiplying the
relative entropy inequality by a negative number reverses it.

**ldb.** The ratio of the forward and reversed path probabilities is
(p/(1−p)) raised to the displacement. The expected displacement in n
ticks is n(2p−1). Equating the log ratio to heat divided by kT assumes
local detailed balance (Seifert, 2012) for the fixed cadence in the text.
The check compares every ten-tick path in both bias directions and at
equal odds. The walker proof covers arbitrary length. A record of the
walk alone does not measure heat.

**73g and HEAT remain open.** Hong et al.'s rounded 1.45 ± 0.35
in units of kT gives (1.45 − ln 2)/0.35 ≈ 2.16. The revised table
prints that calculation alongside the reported comparison. Check the
original estimator, uncertainty and reference before explaining the difference.
The comparison of work, heat, effective temperature and feedback requires
the original experiments. No simulated bead counts as that evidence.

## Position and velocity

**82.** In the common open interval the coincidence set is closed by
continuity. At a coincidence, local Lipschitz control gives a common
neighbourhood in which the difference norm is bounded by its running
supremum times L times elapsed time (include the velocity component in L).
On a short enough interval that factor is below one in either direction.
Thus the set is open too. The Coq theorem newton_never_forgets_locally
in the P19 replay proves uniqueness for existing solutions. Compare
Teschl, Theorem 2.2 and §2.6. No global existence is inferred.

**84.** For the position-only force of Chapter 20, here is a volume
argument requiring no derivative of the force. Fix a compact patch K of
initial conditions whose solutions exist through the time in question.
On a compact tube about those paths the speed and a local Lipschitz
constant are uniformly bounded, by compactness and continuous dependence.
Apply two shears with signed step h, first v ← v+hF(x), then x ← x+hv.
Each preserves Lebesgue measure by translation in each fibre and Fubini.
One step differs from the exact solution by at most C|h|², by integrating
the bounded change of the vector field. For |h| ≤ 1 the pair is locally
Lipschitz with bound 1+C'|h|. Starting with error zero, iterating
e' ≤ (1+C'|h|)e+C|h|² for fixed total time gives uniform O(|h|) error.
For small enough h this estimate keeps the iterates in the tube by induction.
Thus every neighbourhood of the compact final image eventually contains
the numerical image of K, of volume |K|. Outer regularity gives final
volume at least |K|. Apply the same argument backward to get equality.
Exhaust open-time flow domains by compact subsets. The flow and inverse
are locally Lipschitz by the same difference estimate, hence take null
sets to null sets. Inner regularity in each direction extends the result
to measurable patches. This gives the cited Liouville conclusion for
the stated system. The modular shear tests check the order and inverse
of the discrete maps. The continuum argument here is on paper. The
Lean proof for 84b concerns the separate, non-Lipschitz dome.

## Registers and trees

**T11, energy.** Compare the word charge in Demaine et al., §2, with
the chapters' entropy calculation. The unconditional word reset has one
fibre of size 2^w, independent of preparation. A known input has entropy
zero. Uniform input alone need not lose w bits in the whole retained
system if a copy remains. Only add per-step heat bounds if their premises
hold afresh at every step. In the strip a play with m marks pays mw.
The reach and linear-time walls force the respective minimum m.
At an intermediate deadline, feasibility is upward closed in the allowed
marks, since a play may leave marks unused. The exact price theorem
therefore identifies the least bill by the first feasible list. The
check computes distances on actual boards with two through four slots
and up to two marks. Removing the input order from sorting n distinct
keys loses a fibre of n! permutations. An invertible exact transform
has singleton fibres.

**rounding-reading.** The rounding theorem and T23 supply the all-precision
bounds. The independent check uses rational nearest-even rounding on
integers scaled so the smaller mantissa has unit spacing. Multiplying
both inputs by a power of two just scales both outputs. For a uniform
set of pairs, comparing the products of c^c over fibre sizes c compares
mean forgotten bits exactly. This checks all gaps from one through p+2
for p from three to eight and the four-digit widths including gap zero.
The three rounded shears undo in reverse order even modulo 64 because
the other coordinate is unchanged during each update. Compare the
integer lifting construction of Calderbank et al., §3.

**T21.** VisitRoom proves the two inequalities directly in the chapter's
graph game, independently of the attribution to Chan et al. and Kráľovič.
At height h from 5 through 132 put m = h−5. The spine construction uses
m < 128, with m+1 occupied slots leaving seven out of h+3 for the climb.
A visit allows equality at peak load. Requiring another spare slot would
unnecessarily exclude 132. The impossibility in h+2 follows from the
height-five obstruction and restriction to the last branch. The smaller
heights have explicit plays and the general marked lower bound. The
marked construction gives h+2 at all positive heights. The checker
rebuilds the proof, audits its assumptions and checks the independent
visit searches to height six. This says nothing about shortest clean
returns. In particular it leaves T35-DIST open.

## Full distance lists and register sums

**wall-prior and staircase.** Compare the two endpoint conventions before
subtracting. The older marked construction quoted from Li, Tromp and Vitányi
clears its board. Subtracting (M+1)2^(S−2) from the visit wall leaves
3·2^(S−2)−1. This comparison of lengths does not imply an improvement
of that size for the same clean task. The zero-mark limit is their
Corollary 2. The unmarked clean recurrence follows Knill's Theorem 2.1
and the list construction his Lemma 2.5. For Kráľovič's count include
the first site, p=S+1. The attribution to Yokoyama concerns the
unmarked growth rate. Neither the finite calculations nor this comparison
establish priority.

For the number of fours, the clean list at S inherits all the fours
from S−1 and adds a four for each index with two twos. The new twos
arise only from the first pair of ones, alongside the inherited twos.
Hence by induction there are S−1 twos and C(S−1,2) fours. Summing
over all supplies and replacing the single one by a two in each paid
copy gives C(S,3)+M C(S−2,2) fours. Adding the ones and twos gives
the stated endpoint. This covers the small supplies with a zero
binomial coefficient too.

The new search stores positions in increasing order starting at one.
Within a fixed size the rank is the sum over i of C(x_i−1,i).
Grouping by largest element gives disjoint consecutive intervals by
Pascal's identity, starting at zero. Size blocks and mark blocks are
disjoint. Updating a position shifts later indices by one. The suffix
differences in strip_layers.cpp use unsigned arithmetic modulo 2^64.
The final ranks fit in 64 bits. Each addition follows a held square
(including the free origin), and every occupied position can be lifted
at its actual price. An attempt to place past the allocated range
raises an error. A layer is all unseen successors of its predecessor.
Thus the first layer containing a position gives its exact visit time.
The scan checks every entry including the unreachable tail. It visits
20,643,473 board and mark pairs at six slots through two marks, and
427,562,462 boards at seven slots without marks. The last times are
302, 374, 446 at six slots and 833 at seven.

**mixing-scope.** In the zero-mark argument the reversed segment must
consist of legal inverse moves. With an erasure there is no such inverse.
By the checked exact theorem, above the free wall a target requiring
m plain marks requires max(1,m−1) mixed marks. At S=3 the respective
mark counts at 8 are 1 and 1, at 10 they are 2 and 1. The C++ search
uses the span of the registers, so it permits invertible changes of basis.
A discarded independent coordinate gives a hyperplane. A query into a
used coordinate keeps its guard in that hyperplane. With a spare coordinate
the guard may remain anywhere in the old span. These are the cases
enumerated by the checker. At S=3 the Python example alone stops at
three marks. The independent C++ run reaches five, with 668,874 distinct
spans through that layer. At S=4 it finds 1,683,569 through zero and
52,288,017 through one. These truncated searches test the printed numbers.
The general exclusion comes from the proof. The comparison with Lange,
McKenzie and Tapp via Buhrman et al. concerns space with exponential time.
Frank and Ammer's conjecture concerns a wider class of programs. Neither
is used to infer a lower bound for the other model.

## The next configuration

**Remark following turing.** The source check for 109b distinguishes
Turing's configuration from his complete configuration (pp. 231–233).
With the table fixed, equal complete configurations have the same selected
rule or both are stuck. Updating the state, head and tape is therefore
a partial function. A program counter is needed for the same reason.
For terms, select the first redex in preorder and use a deterministic
fresh-name convention or bound-variable indices. Extending by identity
on normal forms is total. No confluence theorem is required. This
construction alone has no implication about equivalence of computable
functions. The Church and register comparisons remain citations. The
assumption about buildable devices is used explicitly in listing(c),
with the formal final-answer and listing checks as prerequisites.

## BRANCH

For the small graphs, define a state by all register words and marks
spent. Taking a permutation of registers preserves the target tests and
takes each move to a move at the permuted destination, including wipes.
For a singleton destination the guard loses that value exactly when
there is no second copy. For a pair the only admissible XOR toggle
cancels a member. Generating each distinct destination word once
therefore visits every legal successor class. Induction on distance
from the empty board proves completeness of each breadth-first layer.
Conversely any representative of a source class has the required
destination word and can realize the move. The verifier repeats every
small search and independently decodes both printed lettered plays,
including the unique wipe and blank returns.

For ordinary trees the two complete subtrees at a fork can be exchanged.
AnySwap.same_clocks proves the transport for both endpoints and prices.
The separately certified TREE-CARDS distances give the clean lower
bounds at heights three to five. The branch check compares both searches
at heights three and four, then checks every guarded placement and lift
on numbered boards for the larger witnesses. The mixed lengths 153
and 427 are upper bounds. No speedup for an external copied output is
inferred from a clean-root time.

For the carry network, each positive-weight edge toggles a whole named
scratch quantity. Keep the subset of output contributions emitted.
An output wire never controls a later operation. Moving a contribution
to the earliest occurrence of its controls preserves the result and
cost, so expanding states this way cannot miss a cheaper schedule.
Dijkstra's minimum applies to this network with these edge weights.
The prerequisite COMPILER replay checks all 8,192 basis assignments
and the published comparison with its pinned interpreter and dependencies.
CX and CCX act on basis inputs without phase. Equality for superpositions
then follows by linearity. The separate phase check is essential for the
compiler using relative-phase gates. Logical depth and decomposed depth
refer to those emitted schedules only.

## Why the full-speed prices require more than a count

**tree-pace-reading.** The general clump bound is checked by tree-pace.
This replay also works backward from the desired forest of waiting heads.
Every node is placed exactly once in a play of length 2N−S. A lift
without a mark of an internal node requires both children. Until the
lift its children therefore cannot have been removed. Induct down to
the first heads that remain or cost a mark to remove. All nodes in
the resulting group are present when the group head goes on. A leaf
can always be lifted for free. Postponing final filling lets us lift
unneeded leaves and omit them from the waiting heads.

For a head of height k either child contributes its entire group up
to a fringe or is itself an internal fringe head. The two choices
are independent. A group with c sites and fringe B costs at least
c+|B| places, justifying the early cutoff. If P is the previous
forest and u the preceding old count the exact peak at this placement
is c+|P|+u. Assemble bottom up and remove internal places top down.
Any d of the |B| supplied heads can then be charged and removed,
leaving g=u+|B|−d old places. A head whose children are still present
can instead be lifted for free, which can only improve this constructed
upper bound. Conversely an optimal original walk gives the same list
of heads, with each paid removal brought forward to the consumption
of that head. Final heads remain. This proves both inequalities.
The backward recursion terminates since the represented node count
drops by c. A play ending below capacity can omit its last lift,
repeatedly, until full, without increasing the mark count.

If one height-three side is completely prepared first, it hands over
one root and g other occupied sites. All free internal releases that
can happen before using the parent may already be made. Without a
return to this branch the second side must fit into 8−1−g sites.
No such zero-mark choice works, whereas interleaving gives zero.
The replay checks all 30 printed and auxiliary values through height
eight and the triangular lower estimates independently of the
chapter's stored table.

## Cross-check of the clean endpoint

At revision 6ee99d6b692ebb57702f49697058593b6686d2d9 of
[yokoyama-lab/reversible-pebbling](https://github.com/yokoyama-lab/reversible-pebbling/tree/6ee99d6b692ebb57702f49697058593b6686d2d9/ErasurePebbling)
I compared the following Lean source statements. This is a source
inspection. The project's Coq checks use the book's own definitions.

| File | Comparison | SHA-256 |
|---|---|---|
| Basic.lean | isErase, IsPlay, Reachable and MstarIs. The target is required, and the budget counts otherwise unavailable removals. | 87fc8d6bce31d443e867e089cbfb522b7a59f7b4d1e1bc25f5d1eb0bf3e879fe |
| Compression.lean | reach_le and conjB2, p≥2, reach (e+2)·2^(p−2) | dab48f42261e87b42bf43dc6e3416ea8aeba625a850b5a35e2d7c9e57a34afff |
| Saturation.lean | theoremA, n≥1, p≥2. Minimum 2n−1 iff the budget reaches estar. | 3a428dfed35516326d5264ac4d17ebed866ffdb70fc886e1229d506a1e17a756 |

The old sentence excluding machine proofs from the references was
too broad. The corrected staircase remark acknowledges both results.
The other comparison is to the visit list. General priority remains
a separate source check.
