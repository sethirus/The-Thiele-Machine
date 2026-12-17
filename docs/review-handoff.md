# Review after the 78-item checkpoint

The starting revision was f60d3aa. Of the 78 reviews then outstanding,
27 now have registered checks. The register also tracks 14 additional
results separately. It contains 765 obligations.
Of these, 714 have checks and 51 remain open. These are review counts.
Several reviews can depend on the same result. The current list always
comes from `make closure-status`. The hard gate remains
`make closure` and requires every replay.

[Proof and experiment notes](../research/frame/completion_pass.md) ·
[Paper crosswalk](../research/papers/review-map.md) ·
[Original requirements](../PROJECT_INDEX.md#tier-1)

## Newly registered

| IDs | What was checked |
|---|---|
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

The two primary-source comparisons for DESK-GROWTH and DESK-RESERVE
are still open. At 4ffdbf5 the public arXiv PDF endpoints for math/0606047,
0801.3306, 1502.04645, 1412.0340, 1512.06801 and 1507.00485 returned
HTTP 403, including the retry outside the sandbox. University pages at
Cornell, Chalmers, UPC and Toronto also failed. The identifiers are
search leads. Verify the actual texts, theorem assumptions, integer
normalizations and relevance before making any priority claim.

On December 17 the proxy refused the cited texts for L-22 with
HTTP 403 even after retrying outside the sandbox. The specific
[1694 Act](https://www.british-history.ac.uk/statutes-realm/vol6/pp495-502)
checks are clauses I, VII and IX, including exceptions to exclusion
from evidence. Compare the reproduced California text with
[section 27320](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=GOV&sectionNum=27320.)
for the time of reception and
[section 27361](https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=GOV&sectionNum=27361.)
for the first page, later pages and exemptions. Neither the two
official links nor the two California Public Law copies returned text.
The earlier bibliography records the author's reading.

## Open proof checks (23)

| IDs | What prevents acceptance |
|---|---|
| DESK-GROWTH | [The strict threshold](../research/frame/DeskThreshold.lean) now handles all integer allowances, arbitrary starts and rounding. [The spectral proof](../research/frame/growth/rate.md) now checks the exponential factor on reachable places. [Both bounds](../research/frame/DeskGrowth.lean) include changing rows and critical rounding. [The degree calculation](../research/frame/DeskPole.lean) also has formal replay. Compare with prior matrix and automata work. |
| DESK-RESERVE | Claim 92i already checks the family and both optima. Compare prior bounds on integer stationary vectors and the fractional maximum with the start constraints imposed. |
| RESERVOIR-READ | Complete both ceilings, including the cancellation correction, zero exponent, mixed inputs and age sum. Match the 64-wire example and the independent comparison. |
| BREAKTHROUGH | Demonstrate the required use of SYNTHESIS and a strict matched advance with independent support under ADVANCE. |
| T35-DIST | Complete the lower certificates for height-six first visits with 11 and 12 slots. The clean times 783 and 723 and visit witnesses 369 and 344 answer different questions. Coq checks the split and both final comparisons. [VisitBranch](../research/uncomputation/tree_clock_tools/checked/VisitBranch.v) isolates the remaining three premises. [CheckedPrices](../research/uncomputation/tree_clock_tools/checked/CheckedPrices.v) reduces all listed branch prices to local potential tests, including walks that return to empty. Certify graph validity, local drawer coverage and the numerical inequalities including the sparse improvements. The C++ replay covers these inputs separately. |
| T35-ROOM | [Converse.decides_both](../research/uncomputation/tree_clock_tools/checked/Converse.v) checks the recursion for both endpoints at every positive height. The two largest threshold rows now have kernel checks. TREE-MEETING covers the clean endpoint at seven. Finish the split at 133. At 133 the other branch can hold two pennies. [Exchange.jump](../research/uncomputation/tree-clock.md#a-visit-that-cannot-leave-a-spare) reduces this to comparing the savings from 136 to 137 at every smaller height with that at 132. The comparison at 133 concerns 134. |
| L-T35, tree-floors | Use the checked thresholds and the height-seven time together with the outstanding split and clean comparisons in each source. |
| TREE-SLOT | The [finite searches](../research/uncomputation/tree_clock_tools/slot_bound.md) match the height-six witnesses at stocks 13 through 16. [The visit threshold](../research/uncomputation/tree_clock_tools/slot_bound.md#one-peak-is-enough) gives at least 477 at stock 17 and an exact 473 at stock 18, settling CV at 17. The [third search at 17](../research/uncomputation/tree_clock_tools/slot_bound.md#the-clock-at-seventeen) reaches 483, matching the five-loan schedule. This gives successive savings of 46, 28, 10 and 4. Certify the finite numerical floors and resolve the remaining CM and CV inequalities. |
| TREE-REACH | Prove or refute the all-height split at the jumps starting with 133 and g(5). |
| TREE-CLEAN | Establish the optimum in minimum space, the two-switch alternatives on exceptional boards and the resulting exponent. |
| MARK-BLOCK | [The visit criterion and three failures](../research/uncomputation/tree_marks/turns.md) are checked. MARK-SPLIT proves the clean decomposition at 2N−1 moves. MARK-WIDE covers all budgets with s ≥ 2^(h−1)+1 and h ≥ 4, plus equality s = 2^(h−1) from height five. Settle the remaining cases requiring repeated placements. |
| MARK-SPEED | The two exact stock predictions fail and the order of growth is proved. Prove or refute diminishing marginal time savings on the remaining clean stocks and on visits. |
| MIX | The bounded reach and distance replays leave the zero-erasure asymptotic clean clock unresolved. |
| HEAT | The conditional results and dome replay do not verify each experimental premise. Reconcile L-73g at original precision, including work versus heat and feedback. |
| wide-room | Validate the unrestricted persistent-space citation for both the tree and triangle at all heights. TREE-PREFIX supplies the conversion to visit space. |
| tree-poly, tree-poly-reading | Check that least-space identification and the source's exact question, including the year and model. TREE-PREFIX checks the timed prefix and spare. |
| wide-numbers | [Fifty labelled grid searches](../research/uncomputation/decomposition/graphs/grid_clock.md) now cover both endpoints through height or side six. Reconcile the tree and least-space dependencies with the full printed remark. |
| hard | [Visit reduction](../research/frame/visit_reduction.md) transfers persistent hardness to unrestricted visiting. Check the original two-input, one-sink reductions and their endpoints. |
| thesis-consequences | Follow the conditional product, shift and heat claims through their hypotheses and verify the named collapse equations under the same notion of a closed system. |
| PAPERS | The crosswalk and table checks now exist. The least-stock theorem, its referenced source and the remaining tree proof dependencies still require review. |
| COVERAGE | Check ordinary prose, notes, assumptions, tables and executable invariants against the complete set of IDs. The TeX environment inventory cannot find all of these. |

## Open evidence checks (23)

| IDs | Evidence required |
|---|---|
| ADVANCE | Independent evaluation against dated comparable results, or preregistered measurements and replication under the alternative route. |
| MONITOR | A registered independent monitor action tied to the exact entry and signed head, or the protocol's decisive negative. |
| PRICE | An eligible independently priced system, preregistration and observable comparisons. Empty samples give no result. |
| BATH | Actual memory measurements with controls for preparation, temperature, correlations, uncertainty and reset. |
| WORLD, L-114, thiele-thesis | A discriminating prediction, the declared closed-system boundary, competing predictions and measurements. The finite models establish conditional statements. |
| L-P27, pt-every | Check the primary passages behind the historical origins, flat order, distinction conservation and history constructions. |
| L-3a, computes-credits | Check substitution, register and tape equivalence sources and the stable-predicate and limiting-output attributions. |
| L-22 | Match the English stamp requirement and California deed recording rule to the specified versions and charging unit. |
| L-56b, L-60d | Verify the cited cache designs, record admission, deposits and contradiction mechanisms against their respective historical implementations. |
| L-63b, L-63c | Compare the exact limit, oracle and mind-change conventions with their sources. Verify the fixed-level hierarchy statement and separate the open equality question. |
| L-73g | [Lean excludes rounding alone](../research/frame/printed-precision.md) for the magnetic comparison. Recheck the original estimators, units, reported uncertainty and effective temperature. |
| L-85, L-103 | Check the cited historical claims about the dome, measurement and black holes, and the assumptions of the barrier-crossing calculation. |
| L-108a, L-108b | Inspect each named averaged collapse model and its experimental claims. Check preservation of the uniform state separately from energy exchange. |
| L-T24 | The endpoint reduction and polynomial-space test are in both editions. Verify both cited hardness sources alongside hard. |
| L-116b | The wipe and swap proofs are in [ch23_wiping](../monograph/checks/ch23_wiping.v). Verify the source-specific claims and single-bath comparison. See the access record below. |

## Open release checks (5)

| ID | Remaining sign-off |
|---|---|
| SOURCES | Complete version, page, scope and priority checks. Preserve earlier primary evidence. Requests for the external PDFs in this pass returned HTTP 403. The GitHub Lean source was accessible. |
| PUBLIC | Reconcile all public copies and descriptions on the final text, retaining the difference between proof and physical interpretation. |
| PRINT | Reconcile the original line and page decisions and inspect every change on the final edition. This pass checks the two corrected passages. |
| BUILD | Rebuild all four PDFs and both text editions and replay the complete proof and test suite on the same final candidate. |
| EDITION | Lock version, dates, rights, citations, receipts, hashes and strict CI against that candidate. Publication remains separate. |


## Additional checks on the remaining work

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
* **L-116b and SOURCES.** At `3b7df37` the primary texts were absent
  locally. The public PDF requests and the retry outside the sandbox
  returned HTTP 403 at the proxy for Wolf (1810.05276), Coiteux-Roy and
  Wolf (2206.01501), Wolpert (1905.05669), the Springer copy of Bennett
  (10.1007/BF02084158) and the Virginia copy of Turing. Alternate
  requests to the arXiv export service, ar5iv and OpenAlex also failed.
  When available compare the tape rules, the accounts of work value
  and repeated use, and Bub’s treatment of Szilard with the chapter's
  own heat-engine analogy. This access check establishes no citation.
