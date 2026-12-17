# How to check the two specialist papers

Use the current source, with section numbers local to each paper.
Labels other than the papers' own labels refer to the mathematical edition.
The ID in each row identifies the replay in scripts/check_closure.py.
Run the numerical cross-check with
`python -m pytest -q tests/test_paper_tables.py tests/test_threshold_reports.py tests/test_sealed_paper.py`.
The table tests read both TeX sources and count all eleven displayed arrays and tables.
Run `python -m scripts.paper_scope` for the [Coq coverage proof](Crosswalk.v).
The checker maps each named and printed paper obligation and each display
to a passage and review. It reads the scheduled dependencies from PAPERS.
For these 21 passages Coq checks that all 66 direct dependencies are
scheduled, each passage has a check bound to its paper, and every plan
meeting these same requirements includes all 66. Additional prerequisites
are enforced separately. This proof takes the human assignments below
as input. Read the mapped statements to judge those assignments.

The table below separates the formal dependencies from the additional paper claims.

## Sealed quantum memory

| Paper passage | Book and specification | Evidence and scope |
|---|---|---|
| §§1–2, one | Ch. 21, App. H, dephasing | X:sealed_dephasing:one and L-91b. One-site resolvent estimate with reference. Test noncommuting and deficient states. |
| §3 | App. H, dephasing | L-91b. Commuting pinchings and data processing on the untouched sites. Correlated flips invalidate the product argument. |
| §4, first theorem | App. H, dephasing | X:sealed_dephasing:theorem. The Bell score is the pass probability. Full pinching excludes positive time above 1/2. |
| §4, last-layer | App. H, last-layer | X:sealed_dephasing:last-layer. Retain the final coherence before dividing. Requires at least one layer. |
| §5, several pairs | App. H, dephasing | JOINT-TEST, L-91b, X:sealed_dephasing:last-layer. Across the reference cut, squared overlap of a product with the maximally entangled vector is at most 1/d by Cauchy–Schwarz. Mixtures preserve the bound. Binary relative entropy decreases in its second argument up to F. Substitute 1/d for F above 1/d, then use the staircase. [JointFloor.paper](../frame/JointFloor.lean) treats zero duration separately. [JointFloor.reserve](../frame/JointFloor.lean) carries the exact comparison through the last layer. The printed binary floor retains the NO term for every k. The weaker kF−h(F) estimate in the mathematical edition alone does not establish this row. |
| §5, resets and added wires | Ch. 21, App. H, dephasing-rate | L-91b, reset-wire. Subadditivity limits the entropy removed by discarding one qubit to one bit. An added wire increases capacity by one. Count each supply once. |
| §6, numerical table | App. H and last-layer | Both §4 rows. Decimal recomputation in test_paper_tables uses full precision before flooring both columns. |

## Room, time and paid erasure

| Paper passage | Book and specification | Evidence and scope |
|---|---|---|
| §§1–2, App. A | Ch. 22, App. I, recipe, cut, lone, timelaw, prices | Each of the five matching X:room_time_erasure rows, L-T14 and L-T18. The two price lists have different lengths. Use check_strip_layers.py to compare every intermediate visit time. |
| §3, unmarked and marked reach | App. I, mixing-wall and mixing-exact | L-T29, L-T33. Use the stated controls on sums. |
| §3 clock table, App. B move array and exclusion | App. I, mixing-clock and five_register_clock.tex | L-T30, L-T30b. The 89 steps prove an upper bound. The five-register kernel replay is required for exclusion. The table test separately executes all printed moves. |
| §3, cleaning link 16 | App. I, overlap_clock.tex | L-T30c. Union of live labels, both endpoint searches and the complete 67-move walk. This is a clean finish. |
| §4 and App. C, both mark tables, triangle diagram | App. I, last-penny and last-penny-reading | L-T22, L-T26, T26-FULL, RETURN-BASE, RETURN-44 and RETURN-69. Check the cuts at 36 and 67 and the range through 133. The diagram numbers the 21 sites. |
| §5, clean construction and exponent | App. I, wide-room and tree-poly | L-T25 and L-T25b. Timing the construction does not minimize the clock. The [source comparison](../frame/tree_stocks.md) and the wide-room and tree-poly checks cover the least stock and construction. See the [other polynomial bound](../frame/tree_stocks.md#another-proof-of-polynomial-time) for the compatible height convention and four external Lean results. |
| §6, small clock table | App. I, tree-floors | PAPER-CLOCKS compares the 18 rows with the Coq statements. FirstRows checks heights one and two. TREE-CARDS covers Small, TREE-PHOTO covers Nine, Finish10, Finish11, Finish12 and Five. TREE-NINE and TREE-TEN cover Six and Short10. The last two rows use nine and ten places. T35-DIST also asks for visits with eleven and twelve places. Neither of those visit times occurs in this table. |
| §6, thm:floors and equality conditions | App. I, tree-floors, tree_fill.tex | X:room_time_erasure:thm:floors, TREE-FILL. Omit the last lift only when another slot can be occupied. |
| §6, thm:thresholds | App. I, tree-floors and tree_branches.tex | TREE-MERGE, TREE-BRANCHES, TREE-FILL and L-T27. TREE-PLAN checks both directions from the executable table to numbered plays at every height. [Printed.paper](../uncomputation/tree_clock_tools/checked/Printed.v) applies Least to both minima at every height through nine, including the two large computations in Fast8 and Fast9. |
| §6, three meetings and six ten-slot prices | tree_routes.tex, tree_ten.tex | TREE-ROUTES and TREE-TEN. Match both outgoing and reverse trips on the same board. |
| §6, reserve, seven and truncated peaks | tree_spare.tex, tree_seven.tex and tree_ranks.tex | TREE-SPARE, TREE-SEVEN, TREE-RANKS. Endpoint room, shortage, involution and the 1,534-step bound have separate checks. |
| §6, eleven and twelve | tree_eleven.tex and tree_twelve.tex | TREE-ELEVEN and TREE-TWELVE check clean minima. A shorter visit is a separate question. TREE-ACROSS proves the split at stock h + 3 for h ≥ 7. [TREE-REACH](../uncomputation/tree_clock_tools/checked/Divide.v) proves the split at minimum stock for every h ≥ 2, including 137 places at height 133. T35-ROOM also checks the clean decomposition through seven. |
| §7, one pass | App. I, or-stream | L-T31. Count integer fibres, including k=1. |
| §7, permutation table, repeated bound, width two, directory recurrence | repeated_passes.tex and or-stream-reading | L-T31b and SCAN. Use the same row on every pass. The test evaluates the table on all eight inputs. |

The paper-only threshold label has its own kernel replay. The last-layer refinement
has its own row in both editions. Keep PAPERS open until every cited
dependency above has a reproducible disposition.
