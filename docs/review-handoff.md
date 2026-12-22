# Review after the 78-item checkpoint

The starting revision was f60d3aa. Of the 78 reviews then outstanding,
41 now have registered checks. The register also tracks 24 additional
results separately. It contains 808 obligations, 5 of them withdrawn.
Of the rest, 785 have checks and 18 remain open. These are review counts.
Several reviews can depend on the same result. The current list always
comes from `make closure-status`. The hard gate remains
`make closure` and requires every replay.

[Proof and experiment notes](../research/frame/completion_pass.md) ·
[Paper crosswalk](../research/papers/review-map.md) ·
[Original requirements](../PROJECT_INDEX.md#tier-1)

## The book and its companion volume

The last two appendices of the book, the count for a sealed quantum
memory and the working for the strip, the tree and the registers, now
form a separate volume, [Workings](../monograph/workings.tex). Its text
is unchanged apart from one pointer that said "this appendix". The book
reports their results in Chapters 21 and 22, its claim ledger still
lists every claim, and its pointers name the companion. The book now
opens with a one-page statement of its claim, closes Chapter 23 on what
that claim is made of, and ends Chapter 22 with the summary of the
penny, register, tree and quantum counts that used to sit in Chapter 23.

The register pins `monograph/workings.tex` beside the book, the
specification and the proof map. Coverage reads it as the units
W-front, W1, W2 and W-sources, and also reads the book's opening pages
(front) and its Sources (sources). The Sources entries in Workings must
be exact copies of the book's entries. The build script compiles
Workings first so the book's and the specification's references to it
resolve.

## What depends on what?

[Clocks.common](../research/frame/Clocks.lean) now checks separate
proof paths for the alarm and the sealed memory. Both paths must
reach TwoBudgets.logarithmic. A fresh replay checked 47 Lean modules
through the joint statement. A negative control asked for a path from
Alarm.clock to Lifetime.order. Lean rejected the missing dependency
even though both assumption reports still passed. See the [third application](../research/frame/collective_rate.md#which-shared-theorem-is-doing-the-work)
for the new use of that inequality in the fresh-wire problem.

Four Coq files explain their independent arithmetic or list checks.
The rebuilt proofs for [EarlierTree](../research/frame/EarlierTree.v),
[OneBath](../research/frame/OneBath.v),
[Marginal](../research/uncomputation/tree_marks/Marginal.v) and
[Crosswalk](../research/papers/Crosswalk.v) passed coqchk.
Neither a dependency scan nor this replay establishes priority.

## Newly registered

[JOINT-TEST](../research/frame/JointFloor.lean) proves the bound in
section 5 of the sealed memory paper for the joint test of k pairs.
Lean checks the exact binary divergence at the comparison score 2^(−k),
the last reserve and the printed bound at zero steps. In the
[two-pair example](../tests/test_joint_floor.py) the weaker estimate
2F − h(F) is negative. The exact comparison gives at most 273 layers,
or 271 with the reserve. This says nothing about joint success from
separate marginal scores alone.

[PAPERS](../research/papers/review-map.md) maps 21 passages of the two
papers to 66 direct reviews. [Coq](../research/papers/Crosswalk.v)
checks the required list against the actual plan including the printed
results and eleven tables and arrays. This is a check on the mapping.
Each underlying proof still has to pass its own replay. The additional
height-six visit times with eleven and twelve places are absent from
the paper's table and remain open in the book.

[MARK-ONE](../monograph/separate_jobs.tex) measures what interleaving
can save at an arbitrary deadline on a complete tree of height at least
two. Splitting the jobs uses the same stock and costs at most one extra
paid lift. The [Coq proof](../research/uncomputation/tree_marks/FirstSplit.v)
goes both ways between the numbered moves and the two jobs. The split
requires one paid lift even when unrestricted cleanup is free.
The clean rebuild and coqchk checked all six proof reports. I checked
the layout on book pages 801–802 and specification pages 262–263.
Text reflows through 851 and 290 respectively. The book's reference
on page 398 now points to 810. Both paper layouts are unchanged.

[COVERAGE](ASSURANCE.md#proof-files-beside-the-book) is registered for
replay (`research/frame/check_coverage.py`). `scripts/coverage.py`
splits the book's chapters and appendices and every research note into
18,842 sentences and table rows, and `docs/coverage` holds one record for
each: register IDs, the Sources review, a checked arithmetic expression,
or `story` for narrative and process lines. A changed sentence changes
its key, so `tests/test_coverage.py` fails until it is read again. The
figures that no other review carried are recomputed in
`research/frame/coverage_figures.py`, including the halting reduction
in `research/frame/DrawerHalting.v`. `scripts/proof_links.py` maps all
786 Coq and Lean sources to the obligations that pin them, and the
replay scans every active proof file for axioms, `Admitted`, `admit`,
`sorry` and undischarged parameters. Run counts that only describe how
large a search was (boards visited, table sizes) are recorded as
statistics of the run and are not rerun, except where the run takes
under a minute.

[PRICE](../research/pointer/paid/README.md) tested the revised second
prediction in two controlled matches under the prior registration at
5bb0c46. It failed with zero passes in sixteen payments. Both teams
received every message. Two altered readings per message changed no
opposing command. The conservative alternative leaves all sixteen open.
Rebuilding from a fresh fetch reproduced all 36 logs and traces. The
earlier 13/14 Ethereum result stands for that separate registered sample.
I checked the new comparison on pages 283–284, the ledger on page 472 and
the specification on pages 68–69. The new passages fit at the existing
page counts. Reflow continues through page 97 in the specification.
The replay for 71c now needs both experiments.

[RATE-LIMIT](../research/frame/weak_rate.md) gives two bounds and a
limit for the series in 91s and 91t. With x = 1−q², its leading term
is ln(1/x)/x. First take the input width to infinity at fixed noise.
[EchoLimits.both](../research/frame/EchoLimits.lean) now verifies this
order of limits for both optimal depth functions. The proof depends
on the shared budget inequality and the explicit encoding.
The strict comparison with the earlier upper coefficient holds at
every fixed retention between zero and one. Lean also checks that
its ratio to either optimum grows without bound as noise weakens.
[Rational intervals](../research/frame/weak_rate.md#how-much-room-did-the-earlier-bound-leave)
compare four choices of retention.

[ECHO-FIVE](../research/frame/FiveWires.lean) makes a [finite comparison](../research/frame/weak_rate.md#what-does-this-change-for-five-incoming-wires)
using the same five incoming wires, retention 0.9 and tolerance 0.01
as the example on S9. The earlier estimate was about 2^245 steps.
[FiveWires.device](../research/frame/FiveWires.lean) gives at most
2^95, uniformly in the working width. The proof checks its dependence
on the two-budget inequality through the two histories and their
common suffix. The exact optimum at five wires remains unknown.
ADVANCE still needs independent review.
The authors explicitly ask about equality with this series on supplement
page S9 of their December draft. The question and the comparison on
page 2 were located in the pinned PDF on December 17.

[FirstRows](../research/uncomputation/tree_clock_tools/checked/FirstRows.v)
proves the first three rows of the paper’s small-tree table. With four
places at height two a ten-move visit is possible and no clean finish
exists at any deadline. PAPER-CLOCKS checks all eighteen rows against the
numbered Coq statements and requires the other proofs on replay. T35-DIST
still includes two visit times absent from this paper.

| IDs | What was checked |
|---|---|
| wide-room, tree-poly | [The published space theorem](../research/frame/tree_stocks.md) covers both persistent endpoints. Coq identifies the walk's stock with the cited minimum, converts parent cleanup to a visit and checks the timed walks at those stocks. The all-height persistent minimum itself remains a cited input. |
| desk-play | [One fixed table](../research/frame/growth/row_play.md) estimates rounded width within a machine-dependent factor at every deadline. Exhausting all fixed choices shows why equality fails. The secondary source comparison leaves priority open. |
| L-73, L-73e, L-73f, L-78, landauer, floor-conditions, ldb | Applied assumptions, physical entropy, zero-energy counterexamples, sign reversal and path odds. The checks distinguish actual laboratory claims below. |
| L-82, L-84 | Uniqueness of existing solutions, a separate volume argument for position-only forces, and the limits of the discrete controls. |
| L-T11, energy, rounding-reading | Word price versus entropy, strip deadlines and exact rational rounding. |
| L-T21 | Coq proof in the graph game for all heights 1 through 132 and small-board replay. |
| wall-prior, staircase, mixing-scope | Every reported layer in the larger strip and XOR searches, and the overlap with Yokoyama's clean results. |
| tree-pace-reading | Independent calculation of the complete published price rows through height eight. |
| turing | Configuration versus observation, stuck states and the scope of the physical hypothesis. |
| L-91s, L-91t | [Both echo rates](../research/frame/collective_rate.md#from-the-physical-wash-to-both-limits) from the full fixed-port update, including the joint history and the trace distance test. Independent comparison remains under ADVANCE. |
| Paper, thm:thresholds | [All 18 minimum stocks](../research/uncomputation/tree_clock_tools/checked/Printed.v) on numbered trees through height nine, with both endpoints and lower exclusions. |
| MARK-WIDE | [All clean budgets](../monograph/mark_savings.tex) when h ≥ 4 and s ≥ 2^(h−1)+1. Coq checks the deficits on arbitrary plays and the savings comparison. The attaining walks have paper proofs and 2,400 replays. |
| MARK-SPLIT | [Every height at the fastest clean time](../research/uncomputation/tree_marks/cut_price.md#the-first-cut-at-full-speed). Sorting and combining cuts give the same answer as allowing any order. For a positive budget the first cut can be the entire left child. |
| TREE-PREFIX | [All heights](../monograph/tree_handoff.tex) for the prefix in tree-poly (iii), including the exact spare test. For every numbered clean parent play there is a shorter visit with two fewer places. Every visit gives a clean parent in less than six times its length. Smallest stocks differ by two. |
| TREE-REACH | [The exchange](../research/uncomputation/tree-clock.md#exchanging-two-clean-jobs) proves the split at every height h ≥ 2 in minimum room, without locating the jumps. |
| T35-ROOM | Both room recursions, numerical thresholds through nine, the height-seven clocks and [the clean formula through seven](../research/uncomputation/tree-clock.md#checking-the-clean-formula-through-seven). |
| cooling-test | [Which step changes the even mixture?](../research/frame/cooling.md) The identity test, temperature counterexample and finite distance estimate are separate from observations of collapse. |
| L-85, outcome-label | [Motion, measurement and evaporation](../research/frame/record_sources/outcome.md). Lean checks how losing the label can lose the incoming state. The historical comparison uses Hawking’s retrospective. SOURCES still covers the original editions. |
| L-103 | [Escape-rate assumptions and sign](../research/frame/record_sources/escape.md). Lean checks the integral and high-friction expression. The 1940 paper could not be read, so the book's Sources entry now rests the escape rate on the lecture notes alone and quotes no page or equation of the paper. |
| L-56b | [Four cache decisions](../research/frame/record_sources/cache.md) in CPython 3.10 and 3.12. Version invalidation and value reuse observed on 3.12.14. The two exhaustion branches were read in source. Historical page checks for IBM, ABA, Michie and monocopy remain in SOURCES. |
| L-63b | [Limit and oracle conventions](../research/frame/record_sources/revisions.md), a Lean equivalence for the strip order and a separate proof for ordinal notations. Page verification of the Putnam extract and the exact citation through Bazhenov et al. remain under SOURCES. |
| L-63c, bounded-ladder | [Cook’s definitions and conditional result](../research/frame/record_sources/hierarchy.md), historical attribution through Fortnow, and a Lean induction on fixed levels. The underlying P versus NP question remains open. |
| computes-credits | [Chandy–Lamport and Turing scans](../research/frame/record_sources/machines.md), the historical attribution through Carroll, and Lean proofs of the two stable cores and the continuous recurrence comparison. Exact finite return and the stopping diagonal have separate checks. |
| TREE-MEETING | [The clean finish in 2,789](../research/uncomputation/tree-clock.md#why-the-two-paths-must-meet) uses paths of 531 and 473 to exactly the same board. The separate checks for the smaller clocks, including the 429-move case, remain mandatory. |
| TREE-ACROSS | [Deadline equivalence](../research/uncomputation/tree_clock_tools/checked/Across.v) at stock h + 3 for every h ≥ 7. T21 identifies this as the least stock through 132. TREE-SEVEN already proves 1,534 moves in ten places. |
| last-penny-reading | [The complete search](../research/uncomputation/tree_marks/census.md) gives no visit at height seven with nine places and one mark. At height six the check separates eight places for the visit from nine for the clean finish. It depends on the formal price theorem and the printed play checks. |
| MARK-GROWTH | [Two stock counterexamples and uniform bounds](../research/uncomputation/tree_marks/speed.md) for the fastest clean price, including the smallest feasible stock. [Ordered cuts](../research/uncomputation/tree_marks/cut_price.md) give exact minima of 15 and 16 in the two examples. |
| MARK-DATA | [General gap and one-mark proofs](../research/uncomputation/tree_marks/gaps.md) in Coq, with explicit child conditions and a certificate for every reported lower bound. |
| MARK-CLOCK | [All 225 budgets and 232 return files](../research/uncomputation/tree_marks/clocks.md) replay in order of time. Coq checks the pruning theorem and the numbered 753-move play. The lower exclusion is exhaustive C++ search. |
| TWO-READS | [Helper width](../monograph/chain_reads.tex) is exactly k−1 for all Boolean requests with two additive readings and one fixed code. The Lean proof handles nonlinear readings and checks the recursive program with arbitrary borrowed bits. |
| ALG-CHAIN | [Word and bit programs](../research/uncomputation/algebraic/chains/README.md) include both clocks for odd splits, a symmetry-reduced two-bit search, and one-item gate translations. Eight links in four slots take 25 game moves. The tested translation takes 43, 67 or 91 gates for two, three or four values. |
| BINARY-CHAIN | [Two borrowed bits](../research/uncomputation/algebraic/chains/README.md#two-borrowed-bits-and-subexponential-time) suffice for every binary chain in subexponential time, even with single-entry reads. The program and proof both count the target among the two bits. |
| ALG-TREE | [Partial child calls](../research/uncomputation/algebraic/README.md#what-if-a-child-leaves-work-behind) disprove optimality of the earlier three-bit schedule at every height from two on. Lean checks the programs and growth bound. The exact height-two minimum remains between 24 and 32. The review replays both comparison tables. |
| TREE-CALLS | Exact minimum with whole child calls, a separate lower bound with interleaving, and restoration on arbitrary starting triples. [Proof and scope](../research/uncomputation/algebraic/README.md#how-much-can-a-different-schedule-save). |
| TOUR | [Wire translation](../research/uncomputation/algebraic/chains/logspace.md#which-wires-does-the-program-actually-use), whole-table reads, address guards, signed carries and restoration. The Python and Coq lists match on three sizes. |
| BRANCH | All small branching searches, two printed schedules, larger witnessed savings, child swaps and the pinned adder comparison. |

The printed IDs below abbreviate labels in the mathematical edition.
The thresholds label belongs to the room and erasure paper. The named
register still specifies the complete burden for each item. An open
proof may already have partial constructions or supporting calculations.

The [archive check](../research/papers/archive-review.md) confirms that
math/0606047, 0801.3306 and 2109.04976 concern matrix iteration, rotor
walks and probability denominators respectively. Discard the earlier
search leads 1502.04645, 1412.0340, 1512.06801 and 1507.00485. Their
archived titles concern feature models, MAP estimation, soft theorems
and magnetic polymers. The full texts for DESK-GROWTH and DESK-RESERVE
remain open. At 4ffdbf5 arXiv returned HTTP 403 on the two older PDFs
including on retry. The university pages at Cornell, Chalmers, UPC and
Toronto also failed. Verify exact hypotheses and priority before
drawing conclusions from the abstracts. A December 17 search found a
[UCLouvain link](https://perso.uclouvain.be/vincent.blondel/publications/09BN.pdf)
for Blondel and Nesterov. The PDF also returned HTTP 403 on retry.
A bibliography entry alone cannot settle the hypotheses.

The direct links for L-22 returned HTTP 403 on December 17. The
[deed review](../research/frame/record_sources/deeds.md) now checks the
British History Online XML in the UK legislation project and a versioned
California code transcription. It includes the remedy for an unstamped
deed and the limits and exemptions on the page charge.


## Page check for PRINT and PUBLIC

The five-wire comparison changes extracted text on book page 674 and
specification page 156 only. I checked both rendered pages. The counts
remain 969 and 335. Every page of both rebuilt papers renders identically
at 105 dpi to the tracked edition.

The correction to the 1937 Turing citation changes extracted text only
on book page 895. The rebuilt page has the reference to p. 161 and
clear spacing before the Chapter 2 sources. The book stays at 969 pages.

The contents on pages 7–8 of both PDFs give these boundaries. For each
revision read the start of the next section as the exclusive endpoint.
The total includes front matter. These ranges describe the main PDF only.

| Section | 94d15ff | 2fa4c7f | Change in pages |
|---|---|---|---|
| Opening through the afterword | 1–401 | 1–447 | +46 |
| Claim ledger | 402–452 | 448–505 | +7 |
| Appendices A–G | 453–528 | 506–582 | +3 |
| Appendix H | 529–553 | 583–678 | +71 |
| Appendix I | 554–665 | 679–890 | +100 |
| Sources | 666–742 | 891–969 | +3 |

The two slips on pages 9–10 and the two desks on pages 345–349 still
pose concrete questions a reader can answer. Chapter 21 grew from 34
to 60 pages. Keep the decision on page 349 in view. With 21 settings
one desk can promise ten presses and the other three. On pages 359–361
the reader must follow a pole calculation before returning to the
examples. Consider moving that derivation to the technical companion
with a direct link in both directions. Preserve the hypotheses, claim
numbers, proofs and replays in any rearrangement. The new build retains 969 and 335 pages.
I checked the one-sentence methods note on page 4, the shorter abstract
and contents on pages 1–6 of the specification, and the new two-input
argument across pages 804–805 and 249–250 respectively. The two paper
builds have unchanged text. After a further edit I checked the ten-press
table and the end of the rising-run proof on book pages 347–350 and
specification pages 163–164. Neither change added pages. Both papers
rendered identically at 105 dpi. These spot checks leave PRINT open.

T30c in the ledger on page 489 uses the clean endpoint. The printed
sequence on page 724 and in the specification on page 211 agrees with
the [tested moves](../research/frame/check_overlap.py). The first visit
to 29 in T30b has a different endpoint. Both PDFs and the paper were
checked together at 2fa4c7f. The rest of PRINT remains open.

After 2265386 the comparison with Yokoyama Lab changed the text on
book pages 439, 805 and 966–969, mathematical edition pages 238–243
and room and erasure paper pages 1–4, 6, 20 and 28–29. I checked
the layout of those pages and the three PDF links to the pinned CBT
proof. The sealed memory paper's text is unchanged. The four page
counts remain 969, 335, 29 and 6 respectively. This is a local
comparison. The whole-edition check still belongs to PRINT.

## Open proof checks (26)

| IDs | What prevents acceptance |
|---|---|
| ROOT | [Root.v](../research/frame/Root.v) proves the three parts for any machine, reading and instruction set, and the count of rises for whole-number readings. [Its check](../research/frame/check_root.py) recompiles all eleven results closed under the global context and runs coqchk. [The tests](../tests/test_root.py) count every machine on up to three states and reject five weakened statements. The book prints it in the appendix section "Where the price comes from" with ledger row P28f, which also gives the counter and the latch as the examples that each premise is needed; the spec prints it as Theorem `spec:root` with its proof. The review is registered. |
| ROOT-LEAN | [Machine.lean](../research/frame/Machine.lean) gives the kernel's definition in Lean, with whole-number prices and a reading into any preorder, and proves the three parts of ROOT, the kernel's floor, and that the two-state latch is a member while the free latch is not. [Its check](../research/frame/check_machine.py) compares ten clauses of the Lean definition with the kernel's text and pins the axioms of nine results. [The tests](../tests/test_machine.py) reject nine weakened sources and a changed kernel clause. The kernel gives its order by a Boolean test and Lean takes any preorder; a room is a finite set where Root.v takes a list without repeats. Both editions state the correspondence clause by clause: the spec in the remark after Theorem `spec:root`, the book in its appendix "Where the price comes from"; ledger row P28f points to Machine.lean. The review is registered. |
| ROOT-STRIP | [RootStrip.v](../research/frame/RootStrip.v) builds the machine from the moves of ch22_toll.v and the record of ch22_settle.v. It is a member whenever the square can be settled at all. Every play is a run with the same bill and every run is a play with no larger bill, so the settle wall and the reach wall are bounds on the machine's total price, and both are attained. Commit merges by Root.raise_merges. A reading of the whole state that never falls is raised at a good board only by a priced move, by Root.no_return. [Its check](../research/frame/check_root_strip.py) recompiles thirteen results closed under the global context and runs coqchk. [The tests](../tests/test_root_strip.py) search the same machine in Python and reject six weakened sources. Both editions print it: ledger row T36 and part (a) of the spec's Theorem `spec:games-as-machines`. The review is registered. |
| ROOT-TREE | [RootGraph.v](../research/frame/RootGraph.v) builds one machine for the penny game on any dependency graph, from the moves of ch22_toll.v, with the answer at a chosen node copied into the record by a priced Commit. It is a member whenever some play covers that node. Every play is a run with the same bill and every run is a play with no larger bill, so a floor on the marks of the plays that cover a node is a floor on the total price of the runs that cover it, and that floor plus one is a floor on the runs that keep the answer. A flip is undone by itself on a graph in which no node is its own predecessor, so by Root.no_return any reading that never falls is raised only by a priced move. [RootTree.v](../research/frame/RootTree.v) takes the complete binary trees: membership for heights 1 to 133, the floor 1 + (h - 6) for h >= 5, and the transfer of any exact game price to the least total price of a run. [RootTreeAll.v](../research/frame/RootTreeAll.v) joins that transfer to prices_through_133 of stem/Jump.v. [RootTreeRoom.v](../research/frame/RootTreeRoom.v) restates the room thresholds T20 and T21 on the machine: a run that covers the root needs h + 2 places at any price, h + 2 places suffice, and for heights 1 through 132 a run of total price 0 covers it exactly when there are stock(h) places, from exact_visit of VisitRoom.v. [Its check](../research/frame/check_root_tree_room.py) replays three results closed under the global context with coqchk, and [the tests](../tests/test_root_tree_room.py) count both thresholds independently on heights 1 to 3 and reject four weakened sources. [The check](../research/frame/check_root_graph.py) recompiles 22 results closed under the global context and runs coqchk; with --all it rebuilds the tree price proofs and replays RootTreeAll.v. [The tests](../tests/test_root_graph.py) compare an independent model on chains, small trees and random graphs and reject thirteen weakened sources. Unlike the strip's settling, a run here need not return the board empty. The sizes of the tree prices are the game's own theorems; the machine supplies the plus one for the record and where the merges fall. [GraphPrice.v](../research/frame/GraphPrice.v) proves, for every graph without a self-loop and so for the tree of every height, that a move with 0 on its card sends no two good states to one and a move with 1 on its card sends two different good states to one exactly when it changes some good state; a paid lift acts exactly when there is a slot, the node is not a source and some predecessor is not a source, and Commit acts exactly when there is a slot and the target is not a source. Five results replay closed under the global context with [check_graph_price.py](../research/frame/check_graph_price.py); [the tests](../tests/test_graph_price.py) check the same statements by enumeration on four small graphs. Both editions print them: ledger rows T36b and T36d and the spec's `spec:games-as-machines` (b) and `spec:card-is-table`. The review is registered. |
| ROOT-MIX | [RootMix.v](../research/frame/RootMix.v) builds the machine from the steps of ch22_mixexact.v: a row of registers, a record, and a priced Keep that copies the answer at a chosen place into the record once a register holds it alone. Each free step names its register and adds into it, so pressed twice it restores the row. It is a member whenever some run holds the answer. Every run of the game is a run of the machine with the same bill and every run of the machine is a run of the game with no larger bill, so the mixing wall bounds every sum of registers by the total price and is attained, and the same wall one mark lower bounds the answers a run can keep and is attained. Keep merges by Root.raise_merges, an erasure of a full register merges, and by Root.no_return any reading that never falls is raised only by a priced move. The timed game without register sums is the set of free runs that use the first two kinds of step, so a first arrival time is the least number of instructions of such a run, and five registers hold answer 29 after 89 free instructions. [RootMixFive.v](../research/frame/RootMixFive.v) joins this to the kernel replay of the five-register time layers: 89, 97 and 105 instructions are the least for answers 29, 30 and 31. [The check](../research/frame/check_root_mix.py) recompiles 17 results closed under the global context and runs coqchk; with --five it rebuilds the time layers and replays RootMixFive.v, checked by coqc with vm_compute as in the five-register CI job. coqchk is not run on RootMixFive.v: it has no vm_compute and would redo the layer computation in the kernel's reducer, and here it ran seven hours and passed 19.9 GB without finishing. [The tests](../tests/test_root_mix.py) compare an independent model on two and three registers and reject eight weakened sources. The wall's size and the arrival times are the game's own theorems; the machine supplies the plus one for the record and where the merges fall. The count of instructions in a run is not a price. [MixPrice.v](../research/frame/MixPrice.v) proves that a move of the register game sends two different states to one exactly when its card says 1, with no exception; Erase merges exactly when its register exists and Keep exactly when there is a register ([the note](../research/frame/mix_price.md), [the check](../research/frame/check_mix_price.py), [the tests](../tests/test_mix_price.py): three results closed under the global context, an independent count over every board of up to two registers, three changed sources rejected). Both editions print them: ledger rows T36c and T36d and the spec's `spec:games-as-machines` (c) and `spec:card-is-table`. The review is registered. |
| ROOT-ALARM | Withdrawn on December 18, 2026; [the index](../PROJECT_INDEX.md#withdrawn) keeps the row and the reason. A machine was built in Lean whose reading was the risk so far and whose price was the width of a check. It satisfied the definition and was removed: cumulative risk is not a record anyone keeps and relies on, and it was chosen only because it never falls. The alarm's clock is proved in [Alarm.lean](../research/frame/Alarm.lean) from the alarm's own inequality about one noisy check and does not use the machine's definition. |
| ROOT-MEMORY | Withdrawn on December 18, 2026; [the index](../PROJECT_INDEX.md#withdrawn) keeps the row and the reason. A machine was built in Lean whose reading was the entropy of safe and box and whose priced step was the noise tick. It satisfied the definition and was removed: the noise destroying the memory is not a record being kept, and the total price was the number of ticks under another name. Both lifetime ceilings are proved in [Linked.lean](../research/frame/Linked.lean) and [Lifetime.lean](../research/frame/Lifetime.lean) from the model's own inequalities about the noise and do not use the machine's definition. |
| ROOT-RESERVOIR | Withdrawn on December 18, 2026; [the index](../PROJECT_INDEX.md#withdrawn) keeps the row and the reason. A machine was built in Lean whose reading was how much of the pair is gone, with the noise and each delivery priced at one. It was removed for the same reason as ROOT-MEMORY, and for a fault of its own: it let a delivery be any channel on the box, where the book's supply is a fresh blank or a wipe, so the noise itself counted as a delivery. A claim made from that model, that no reading can rise at the noise alone, is withdrawn with it. The balance and the paid rate are proved in [Refill.lean](../research/frame/Refill.lean) and do not use the machine's definition. |
| ROOT-LINK | [The check](../research/frame/check_rooted.py) follows the proof of each result about the strip, tree and register machines with Print All Dependencies and compares what it reaches with [the record](../research/frame/rooted.json). Nine results reach the base: the three membership proofs reach the whole definition, and "the keeping move sends two states to one" and "every reading that stays is paid" reach the root theorem. Six results are sizes: two strip walls, two tree floors and two register ceilings. Each reaches only its game's counting theorem and neither the definition nor the root. The check fails when a result changes side, so a size cannot be reported as following from the base. [The tests](../tests/test_rooted.py) change the record six ways and the report once, and each change fails. The registered row asks that every headline theorem reach the definition and the root; the sizes do not, so the row as worded was withdrawn on December 18, 2026, and [the index](../PROJECT_INDEX.md#withdrawn) keeps it with the reason. An earlier version bundled each membership proof with its bounds into one "law" and counted the bundle as reaching the base; that was removed. Neither edition prints the record and no review is registered. |
| ROOT-PARTS | [What the base proves and what each model adds](../research/frame/base_and_models.md) lists the three results of the root, three proved comparisons where the same base gives different sizes, the nine game results that reach the base, the six sizes that do not, and for each game's rule a member that drops the rule and passes the size: the registers for the strip's rule, and the three-bit tree program and the two-bit chain program for the other two. [Kept.lean](../research/uncomputation/algebraic/Kept.lean) builds those two programs as machines with a kept record and proves them members; [its check](../research/uncomputation/algebraic/check_kept.py) compiles it from source and [the tests](../tests/test_kept.py) reject five weakened sources. A test holds the note to [the record](../research/frame/rooted.json). The alarm and the two boxes are listed as models that are not built as machines, with their own premises. The spec prints the table as the remark `spec:base-and-models`, with a member that drops each game's rule; the book prints the same table at the end of "Where the price comes from", after the three steps the root supplies to every proof of a size. The review is registered. The note also records the room rule of row 92d fed the strip game's table ([strip_law.py](../research/frame/strip_law.py)): its output is the same for 2, 3 and 4 slots, so it does not return the wall. |
| ROOT | [The closed world first](../research/frame/closed_world.md): [Closed.v](../research/frame/Closed.v) proves that a finite lossless world settles nothing, that a finite lossless whole admits no merge in its parts, that a part writing into blank room needs as many blank states as its largest merge and that this is enough, that every finite machine is the visible part of a lossless world with an endless outside, and that the Chapter 0 definition follows at the table's price. Seven results replay with [check_closed.py](../research/frame/check_closed.py). [CopyMemory.v](../research/frame/CopyMemory.v) places a three-copy memory in the same picture: noise on the whole is lossless, the stored bit does not stay, and correction needs exactly four blank outside states a round. [ClosedNoisy.v](../research/frame/ClosedNoisy.v) proves the first result of Closed.v again through the spec's noisy theorem, since a move that loses nothing is a table of chances that keeps the even spread, and proves the noisy no-entry theorem on a finite set through the quantum one, since a table gives a linear, positive, unital map on diagonal inputs; five results replay with [check_closed_noisy.py](../research/frame/check_closed_noisy.py) using only the standard library's real-number and classical axioms. [OnePress.lean](../research/frame/OnePress.lean) proves in Lean that the room law of row 92d, after one press from every state with one row of outside room, holds exactly when no button sends more states to one state than its ticket count, the count Forced.v proves in Coq. Comparison with Bennett, reversible circuits and Stinespring is not made. The quantum memory bounds are not joined. |
| ROOT | [The price a table forces](../research/frame/forced_price.md): [Forced.v](../research/frame/Forced.v) reads the price from the table (1 on a move that sends two states to one) and proves it is a toll in finite room, the least price covering every merge, and that the toll as defined leaves a scratch wipe free. It also proves that the least number of tickets covering one press is the most states the move sends to one. Any finite machine that stops is a member with nothing on its card, and stopping sends two states to one. A move that sets the machine to its start from any state needs a ticket for every state. A finite machine whose reading stays is a member exactly when one of its yes-or-no questions is. Under the stay-put convention of rows 5, P14 and P15, halting merges in any room; without that convention it need not. Twenty-two results replay with [check_forced.py](../research/frame/check_forced.py). The definition in the book is unchanged. [StripPrice.v](../research/frame/StripPrice.v) proves for any number of slots that every free move of the strip game is one to one on good boards and every priced move that changes a state sends exactly two to one. The card also charges 1 for lifts on squares 0 and 1, which change nothing. [OpaqueRegisters.v](../research/frame/OpaqueRegisters.v) proves that registers holding chain values whole, with step, undo, copy, undo copy, swap and paid wipe, reach exactly the penny wall ([note](../research/frame/opaque_registers.md)). The link to row 92d over strings of presses, the tree and register games at every size, and merges among boards a play actually meets remain open. |
| ROOT-LINK | [The check](../research/frame/check_rooted.py) follows the proof of each result about the strip, tree and register machines with Print All Dependencies and compares what it reaches with [the record](../research/frame/rooted.json). Nine results reach the base: the three membership proofs reach the whole definition, and "the keeping move sends two states to one" and "every reading that stays is paid" reach the root theorem. Six results are sizes: two strip walls, two tree floors and two register ceilings. Each reaches only its game's counting theorem and neither the definition nor the root. The check fails when a result changes side, so a size cannot be reported as following from the base. [The tests](../tests/test_rooted.py) change the record six ways and the report once, and each change fails. The registered row asks that every headline theorem reach the definition and the root; the sizes do not, so the row as worded was withdrawn on December 18, 2026, and [the index](../PROJECT_INDEX.md#withdrawn) keeps it with the reason. An earlier version bundled each membership proof with its bounds into one "law" and counted the bundle as reaching the base; that was removed. Neither edition prints the record and no review is registered. |
| DESK-GROWTH | [The strict threshold](../research/frame/DeskThreshold.lean) now handles all integer allowances, arbitrary starts and rounding. [The spectral proof](../research/frame/growth/rate.md) now checks the exponential factor on reachable places. [Both bounds](../research/frame/DeskGrowth.lean) include changing rows and critical rounding. [The degree calculation](../research/frame/DeskPole.lean) also has formal replay. [The product comparison](../research/frame/growth/row_play.md#how-much-follows-from-matrix-results) checks one maximizing sequence at all deadlines and the effect of clearing denominators. [The comparison with prior statements](../research/frame/growth/prior/README.md) finds the unrounded law in Zijm's 1982 thesis (Theorem 3.6) and, for every finite nonnegative set, in Bui's Theorem 3. Above base one the rounded order follows from them. The rounded order at base one was not found. Blondel and Nesterov 2009 state the equality for independent rows. Zijm 1984 and Rothblum 1975 were read. Rothblum and Whittle 1982 and the 2022 and 2025 journal texts could not be read; the owner decided the book claims no priority there and relies on the arXiv versions read, so every clause of the comparison is verified. The review is registered: its replay rebuilds every desk proof, the second fixed wheel, the comparison record and their tests. |
| DESK-RESERVE | [The anchored source comparison](../research/frame/growth/stationary.md) connects 92i to the two existing normalizations and proves the exact cutoff at two in this class. [Two seven-place walks](../research/frame/growth/stationary.md#can-the-same-probability-denominator-hide-two-different-bills) now separate equal denominators and equal fractional optima from the whole reserve in Lean. [TwoWheel](../research/frame/growth/two_wheel.md) proves both optima for the second family and reconciles the one-setting difference at 23 places. [The comparison with prior statements](../research/frame/growth/prior/README.md) identifies the whole reserve with the primitive period vector (Björner and Lovász 1992, Proposition 4.1), its tree form with Lemma 2.8 of Farrell and Levine, and the real optimum with the principal ratio. The cutoff at two and the two families were not found. Friedman 1990, Eriksson 1991, Kari 2003 and Chung 2005 were read and state neither, and stationary.md now says so. The review is registered with the same replay as DESK-GROWTH. |
| RESERVOIR-READ | The local Lean replay through both echo limits passed, including the correction, zero crossing, mixed deliveries and delivery ages. [The 64-wire example](../research/frame/backwards_read.md#what-changes-for-the-64-incoming-wires) and the five-wire bound have individual proofs. The [device and suffix proofs](../research/frame/backwards_read.md#which-histories-have-to-use-the-coins) distinguish a guarantee for every input from a conditional guarantee on biased deliveries. Obtain the independent comparison under ADVANCE. |
| BREAKTHROUGH | Demonstrate the required use of SYNTHESIS and a strict matched advance with independent support under ADVANCE. [Connected.lean](../research/frame/Connected.lean) follows the constants in each proof term, and [its check](../research/frame/check_connected.py) compares the result with [the record](../research/frame/connected.json). `Lifetime.sealed`, `Alarm.clock` and `Refill.paid` reach `TwoBudgets.logarithmic`. The linear ceiling `SealedMemory.sealed_memory` reaches none of the shared theorems. So the use of the shared theorem is shown for the order n / ln n and not for the linear ceiling. The matched comparison and its limits are under ADVANCE, which is open. |
| T35-DIST | Withdrawn by the owner on December 20 (see the withdrawal table in PROJECT_INDEX.md). The first visits of 369 and 344 moves at height six with eleven and twelve places are attained by the checked plays in Visits; their minimality rests on exhaustive search and the T35 ledger row says so. The partial price checks listed in the work log remain as they were. |
| L-T35, tree-floors | Reviewed: [one replay](../research/frame/check_tree_floors.py) compiles the floors, the card and peak proofs and Divide.v, whose minimum_visit proves the split of (v) in the least room at every height; the stale note that called the 133 case open is corrected, and the clock at 133 is not claimed. T35-DIST is withdrawn. |
| TREE-SLOT | The [finite searches](../research/uncomputation/tree_clock_tools/slot_bound.md) match the height-six witnesses at stocks 13 through 16. [The visit threshold](../research/uncomputation/tree_clock_tools/slot_bound.md#one-peak-is-enough) gives at least 477 at stock 17 and an exact 473 at stock 18, settling CV at 17. The [third search at 17](../research/uncomputation/tree_clock_tools/slot_bound.md#the-clock-at-seventeen) reaches 483, matching the five-loan schedule. This gives successive savings of 46, 28, 10 and 4. Certify the finite numerical floors and resolve the remaining CM and CV inequalities. |
| TREE-CLEAN | Establish the optimum in minimum space, the two-switch alternatives on exceptional boards and the resulting exponent. |
| MARK-BLOCK | [The visit criterion and three failures](../research/uncomputation/tree_marks/turns.md) are checked. MARK-SPLIT proves the clean decomposition at 2N−1 moves. MARK-WIDE covers all budgets with s ≥ 2^(h−1)+1 and h ≥ 4, plus equality s = 2^(h−1) from height five. MARK-ONE bounds the extra cost by one at any deadline. Settle equality when repeated placements are needed and the minimum bill is positive. |
| MARK-SPEED | The two exact stock predictions fail and the order of growth is proved. [The endpoint comparison](../research/uncomputation/tree_marks/marginal.md) only needs split optima at the outer budgets. The time-ordered searches reach both counting floors at all 46 measured stocks. The independent budget-ordered replay agrees byte for byte on all nine height-five rows at stock 12 and all 27 height-six rows at stock 9. Proved so far, at every budget: clean plays in rooms above half the leaves ([HalfRoom.v](../research/uncomputation/tree_marks/HalfRoom.v)); first visits from the leaf count ([ReachRoom.v](../research/uncomputation/tree_marks/ReachRoom.v)), from 3 · 2^t − 2 places at height 2t and 2^(t+2) − 1 at height 2t + 1 ([ReachSplit.v](../research/uncomputation/tree_marks/ReachSplit.v)), and from the proved thresholds at heights 2 to 7 ([VisitBridge.v](../research/uncomputation/tree_marks/VisitBridge.v)); the first comparison for clean plays in rooms from max(2·best(H − 2) + 1, best(H − 1) + 2) up to half the leaves of the tree with 2^H leaves, at every height ([SmallRoom.v](../research/uncomputation/tree_marks/SmallRoom.v)); the comparison with middle budget k in rooms from max(2·best(H − k − 1) + 1, best(H − 1) + 2) up to 2^(H − k + 1) − 1, from the group floor at every budget and a left spine of splices ([Spine.v](../research/uncomputation/tree_marks/Spine.v)), and with the proved clean thresholds as the base at heights 2 to 7 the first comparison from best(H − 1) + 2 places at heights 4 to 8 ([CleanBridge.v](../research/uncomputation/tree_marks/CleanBridge.v)). Still to prove or refute: every comparison for clean plays in rooms at or below half the leaves outside those ranges, and every comparison for first visits below the thresholds at heights 2 to 7 and below the ReachSplit.v rooms at greater heights. |
| MIX | [Label counts and time](../research/frame/overlap.md) give the ordinary clean exponent for sublinear excess support, an unconditional superlinear floor and exact clocks for five registers cleaning 16. [MIX-RANGE](../research/frame/bins.md) allows moving intervals. Any fixed exponent gain requires a linear excess of widely separated labels at once. The audit half is carried by the registered reviews of L-T29, L-T30, L-T30b, L-T30c, L-T31, L-T31b, L-T32 and L-T33, each with its own replay. Open: the unrestricted exponent. |
| HEAT | [The audit](../research/papers/heat-audit.md) lists every clause of rows 73–76, 84 and 84b with its kind, its units and the registered check behind it. [check_heat.py](../research/papers/check_heat.py) reruns the book's bead simulation at both time steps and matches all six table rows, the last row's errors, both fitted constants and the prose arithmetic. The Gavrilov and Bechhoefer supplement was read on December 19 and agrees with the book: size ratio 2, reversible work ln 2 ± ½ ln η. The published journal versions were not read; the preprints are relied on. The review is registered and replays the thermal Coq batch, the Lean dome, the reset reports and the simulation. |
| tree-poly-reading | [The 2016 manuscript](../research/frame/tree_stocks.md) verifies the recurrence, endpoint and first open question. It counts the starting board and counts height in nodes. At 052c5e7 the check stopped at 299 and omitted the final subtraction of two. The [corrected calculation](../monograph/checks/ch22_wide.py) compares the sum and difference recursions at all 301 heights and tests the full inequality. [EarlierTree](../research/frame/EarlierTree.v) proves the fixed-power implication from the source recurrence. Both three-link splits and the six minimum-stock rows now have a [direct comparison](../research/frame/tree_stocks.md#why-two-lists-of-times-differ). The [Yokoyama Lab comparison](../research/frame/tree_stocks.md#another-proof-of-polynomial-time) checks four Lean results, including another polynomial bound. Reviewed: [one replay](../research/frame/check_tree_reading.py) runs every check the remark cites, including the two papers by digest and page and the Coq bound $3^{h-6}(2375+h)$. T35-DIST was withdrawn; the remark's exact clocks through height six rest on T35-ROOM. |
| wide-numbers | [Fifty labelled grid searches](../research/uncomputation/decomposition/graphs/grid_clock.md) now cover both endpoints through height or side six. Reviewed: [one replay](../research/frame/check_wide_numbers.py) runs the chapter's search check and the full census; the tree rows at height six rest on T35-ROOM, the Coq floors on the any-graph and wide-room reviews. |
| COVERAGE | Reviewed: [scripts/coverage.py](../scripts/coverage.py) splits the book and the notes into sentences and table rows, and [docs/coverage](coverage) gives each an owner: a register ID, SOURCES, story or checked arithmetic. The [replay](../research/frame/check_coverage.py) reruns the figures, the proof-file links and the axiom scan. |

[Claim 60d](../research/frame/record_sources/README.md) now links the
work, admission and deposit rules to versioned source lines. All nine
files matched the online check. The two RFC copies contain the same text.
This review does not establish reliance on a particular entry.

## Open evidence checks (8)

| IDs | Evidence required |
|---|---|
| ADVANCE | [Compare the same echo depth and order of limits](../research/frame/weak_rate.md). Independent evaluation against dated comparable results, or preregistered measurements and replication under the alternative route. The [December 17 comparison](../research/frame/advance/README.md) read Ben-Or, Gottesman and Hassidim (arXiv:1301.1995v1) and the later work it could reach, and matched `Lifetime.sealed` to their closing question on p. 13 clause by clause. It finds the question answered with qualifications: the registered statement uses the Bell test where the source uses distance from separable states ([Kept.lean](../research/frame/advance/Kept.lean) restates it for the negative part), the order holds only from about 2^24600 wires at p = 0.1 and target 0.4, and the lower bound uses one unitary on all wires per step. No independent reader has checked it, so this stays open. |
| MONITOR | The [archived pages](../research/pointer/results-ct.md#independent-monitor) identify the actual precertificate. The monitor reports a different head and its revocation request failed. Find an independent action tied to both this entry and the registered signed head, or a decisive negative under the original protocol. |
| BATH | Actual memory measurements with controls for preparation, temperature, correlations, uncertainty and reset. |
| WORLD, L-114, thiele-thesis | A discriminating prediction, the declared closed-system boundary, competing predictions and measurements. The finite models establish conditional statements. |
| L-P27, pt-every | The [opening texts](../research/frame/record_sources/machines.md#three-different-starting-points-for-p27) locate Euclid I, Abbott §20 and Hegel §134. Check the print translation, the remaining authors, flat order, distinction conservation and history constructions. |

## Open release checks (5)

| ID | Remaining sign-off |
|---|---|
| SOURCES | Reviewed: [every Sources entry has a record](../research/papers/sources/README.md) saying whether a free copy was read, a repository review read it, or it could not be read, with a verdict on each claim the book makes about it. An unread work carries only plain attributions. Every sentence naming a cited author is tied to a record or to a recorded reason. The [replay](../research/papers/sources/verify.py) checks all of this against the current book; `--online` refetches the copies. Earlier primary evidence, including the December 13 recheck, stays in [source-check.md](../research/papers/source-check.md). When this review was registered every other review was replayed on the corrected book. TREE-TWELVE is the exception: its proof files did not change, its two book-reading test files were rerun, and its kernel replay last passed on the hosted runner at `299296c`. |
| PUBLIC | Reconcile all public copies and descriptions on the final text, retaining the difference between proof and physical interpretation. |
| PRINT | Reconcile the original line and page decisions and inspect every change on the final edition. This pass checks the two corrected passages. |
| BUILD | Rebuild all four PDFs and both text editions and replay the complete proof and test suite on the same final candidate. |
| EDITION | Lock version, dates, rights, citations, receipts, hashes and strict CI against that candidate. Publication remains separate. |


## Additional checks on the remaining work

* **MONITOR.** At `4f92c51` the December 17 repeat requests for the
  two crt.sh pages returned HTTP 403, including the retry. A public
  code search for the root prefix, timestamp 1797155217144, tree size
  3117741433 with TrustAsia, and the leaf name found no matches.
  The snapshot replay checks the log row and the entry row separately,
  including the exact 772 bytes under the signed leaf. A different
  published size, an absent root and no search hits cannot establish
  that nobody acted. Test any newly available action record against
  the signed root in [the observation](../research/pointer/observations/ct.json).
* **L-3a.** On December 17 the [machine-model sources](../research/papers/reviews/machine_models/README.md)
  were read: Turing (1937) in full, the appendix of Turing (1936),
  Church (1936) and, from the scan the author supplied at Carnegie
  Mellon, Shepherdson and Sturgis (1963), pp. 217–223 and 235. The
  register paper proves that its machines and Turing machines compute
  every partial recursive function and never stop where it has no value.
  It outlines the converse on p. 217, sets economy aside on p. 218 and
  compares neither time nor storage. The row and the Sources entry now
  say that. The form with unanswered inputs rests on the
  [three-model comparison](../research/frame/record_sources/machines.md).
  The review is registered.
* **L-73g.** On December 17 the [reset reports](../research/papers/reviews/reset_experiments/README.md)
  were read: Jun, Gavrilov and Bechhoefer; Gavrilov and Bechhoefer;
  Dago and Bellon; Bérut, Petrosyan and Ciliberto (2013 and 2015);
  Hong and three coauthors; Gaudenzi and four coauthors. Every printed
  figure matched its source in value, error, unit and quantity. The row
  and five book sentences were corrected: a reset to the smaller of two
  unequal wells costs more than the limit, and the bead fit is for the
  mean heat of trials that end in the chosen well. Only Hong was read as
  published; Sources now names the preprints read. The review is
  registered.
* **L-T24, hard, L-108a and L-108b.** On December 17 the arXiv texts
  were read and matched clause by clause: the
  [pebbling hardness record](../research/papers/reviews/pebbling_hardness/README.md)
  for Chan and his coauthors (arXiv version 1 and the conference author
  copy), and the [collapse-model record](../research/papers/reviews/collapse_models/README.md)
  for Carlesso and five coauthors, both XENON versions, Smirne and Bassi,
  and Allori and three coauthors. The four reviews are registered. The
  printed rows now name the white-noise condition, the pair Ghirardi,
  Rimini and Weber proposed, and Smirne and Bassi's equation. The
  Gilbert–Lengauer–Tarjan paper returned HTTP 403 at SIAM, ACM and
  Princeton; row T24 says it is known through Chan and his coauthors.
  The same reading supports every step of thesis-consequences, whose
  deductions now have a formal file.
* **L-108a, L-108b and SOURCES.** At `0903359` the two arXiv
  requests (2203.04231 and 2506.05507) and the Nature and APS
  article requests returned HTTP 403 even on retry. A
  [publication listing](https://github.com/cecilia-ferrari/cecilia-ferrari.github.io/blob/824bd735aa7b6e4de2932b7e4a62b0574cb21876/content/publications/xenonnt-quantum-collapse/index.md)
  matches the XENON title, journal, volume, article number and DOI.
  It gives no parameter limits. Check the original exclusion plot,
  conventions for the noise and the treatment of dissipation.
* **L-P27 and pt-every.** The December 17 retry at `0903359` also
  returned HTTP 403 for Scott, Heylighen, Varela, Kauffman, Wheeler,
  both Lamport papers and Anderson–Gouda. The GitHub search located
  [excerpts](https://github.com/erkkimon/brain-implant-philosophy/blob/a91390f85274050126f59153fa45cbebcf9584f3/_implant/raw/lamport-1984-2012-buridans-principle.md)
  on continuity and a large-file pointer for a possible Wheeler copy.
  Neither verifies the quoted pages. Check Lamport's distinction
  between the missing uniform deadline and the fate of one request
  against pages 1 and 12 of his revision.
  A later reading the same day is recorded in
  [the Pointland source review](../research/papers/reviews/pointland_sources/README.md):
  eighteen files were fetched and matched to row P27 and the remark,
  clause by clause. The clause on Anderson and Gouda said more than
  their paper, whose model has no arrival times, and the row and the
  book now give their result as they state it. On December 19 the
  author's site served Heylighen (1989); both quotations in the
  Sources entry are his, and every clause of the remark is now carried
  by a text that was read. The remark's obligation is registered and
  replays `verify.py --remark`. Three clauses of row P27 stay
  unverified: the film The Point!, Spencer-Brown's Laws of Form and
  Kleene (1952) section 64. The film's line is carried so far only by
  two secondary texts, the encyclopedia article and a transcript site.
  Both books are lending copies on Open Library, which needs a
  borrower's account. The validator names the three and exits with
  status 2 until each has been read, so L-P27 is not registered.


* **COVERAGE.** At `30eab12` the history check ran past the 15-second
  deadline under concurrent proof compilation. Scanning labels once
  and reading the two source trees through the existing Git batch
  preserved the checks for all 182 register revisions. For comparison,
  record the sorted `prior` IDs by revision immediately before their
  subset test and serialize with Python `json.dumps(rows, sort_keys=True)`.
  Both scans gave SHA-256
  `64fe566416afd40651f6217f5751333ddf1890a408b2842b7410a1f694aa9d8b`.
  Run `python -m pytest -q tests/test_closure.py -k repinning` on later
  editions. The history advances, so the digest will change.


* **TREE-SLOT.** At `3b7df37` the sixteen-place lower search with ten
  peaks still gives 509 against the 511-move play. To repeat the trial
  in a temporary copy of [slot_bound.cpp](../research/uncomputation/tree_clock_tools/slot_bound.cpp),
  use ten coordinates. Compare both final bytes separately in `dom`
  and keep the first eight in `packed`. In `check_paths` use ten
  six-bit lanes with high bit 32 and require that the stock is below 32.
  With `g++ -O3 -std=c++17` and arguments `6 16 10 --audit` the
  427,161 cards gave 153,335,976 offers. Both directions gave
  665, 607, 553, 511, 509, 509, 509. A pair of offers that meet on
  the same card can still disagree about the actual board. Check the
  joint endpoints before claiming a saving.
  At `860fa69` the nine-peak trial also split the refined cards on
  six further distances. Increase the key length to max_stock + 15.
  In the refined branch use columns max_stock + 9 through + 14 with
  triples (15,12,2), (15,10,5), (16,12,4), (15,9,6), (16,11,5) and
  (15,10,3). Arguments `6 16 9 --audit-refined` verified 1,216,047
  cards and 197,045,977 offers. The lower bound stayed at 509.
  Load six rose to 511, leaving only loads five and seven at 509.
  The later `6 16 10 --audit-ten` run separates more endpoints. Both
  directions give 665, 607, 553, 513, 511, 511, 511. This resolves the
  earlier 509 question by finite search.
* **thesis-consequences.** [Two proof files](../research/frame/thesis_consequences.md)
  state each deduction of the remark as a theorem and prove it by
  calling the theorem already proved for the result it cites. The
  thesis is a hypothesis throughout. The note lists the limits: the
  quantum sentences are in the coordinates of the cited results, the
  heat sentence is the form for plain chances, and the Coq statement
  about basis lists and the Lean statement about tensor products are
  joined on the page, not in one formal statement. The cited sentence
  on collapse laws rests on the registered collapse-model review. The
  review is registered.
* **L-116b.** On December 17 the [sources of row 116b](../research/papers/reviews/row_116b/README.md)
  were read: Turing (1936), Bennett (1982), Wolf, Coiteux-Roy and
  Wolf, Wolpert in all three arXiv versions, Bub, and Szilard in the
  1964 translation. Every quotation in the book is exact. Two things
  were corrected. The row's citation list now names Turing, on whom
  two of its sentences rest. The two sentences quoted from Wolpert are
  only in arXiv version 3 of August 5, 2025, and the Sources entry now
  names that version. The published texts of Wolpert, Wolf and Bub and
  Szilard's German original were not obtained; no clause rests on them
  alone. The comparison with perpetual motion is marked as the author's
  reading, and no source read makes it. The review is registered.
* **L-116b and SOURCES.** The [scan replay](../research/frame/record_sources/machines.md) now checks erasure on pp. 231 and 234. The physics sources below still need review. At `3b7df37` the primary texts were absent
  locally. The public PDF requests and the retry outside the sandbox
  returned HTTP 403 at the proxy for Wolf (1810.05276), Coiteux-Roy and
  Wolf (2206.01501), Wolpert (1905.05669), the Springer copy of Bennett
  (10.1007/BF02084158) and the Virginia copy of Turing. Alternate
  requests to the arXiv export service, ar5iv and OpenAlex also failed.
  When available compare the tape rules, the accounts of work value
  and repeated use, and Bub’s treatment of Szilard with the chapter's
  own heat-engine analogy. This access check establishes no citation.
