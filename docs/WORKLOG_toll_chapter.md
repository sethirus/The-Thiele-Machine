# Work log: the chapter "Time, space and the toll"

This file is the durable record of an overnight autonomous build of one new chapter for the
book, so that every resumed turn starts from the same place. It is a log, and it stays
plain: what is decided, what is proved, what is checked, what is open. It will be removed or
folded into the repository's documentation when the chapter is finished.

## The job

One new chapter, placed after "Keeping without the heat" (chapter 21), so that it becomes
chapter 22 and the ledger becomes chapter 23. The chapter does three things:

1. The space-merge law. On a chain of N dependent steps with S pebbles (room) and M merges
   (irreversible erasures), the farthest reachable square is exactly
   N_max(S, M) = (2^S - 1) + M * 2^(S - 2) for S >= 2, and 1 for S = 1.
   Equivalently a chain of N steps needs M >= ceil((N - 2^S + 1) / 2^(S-2)) merges.
   Both directions proved on the page, checked exhaustively in Python, proved in Coq.
2. The time-space-merge law. Put time T (moves) on the clock. The exact frontier linking
   N, S, T, M on a chain, from Bennett (M = 0) to Turing (M free). The headline: a linear time
   budget forces a strict minimum merge rate even with plenty of pebbles.
3. Two real graphs: an N-point FFT butterfly network and a sorting network or hash chain, with
   explicit minimum merge counts, and under chapter 20's Landauer premise a macroscopic
   energy floor.

Side task: close the unverified Wirth and Zhang Corollary 2.9 link in the math spec's
bibliography note (chapter 21 citation).

## Where things live

- Research scripts (scratch, not committed): the exhaustive searches `pebbles.py`,
  `potential.py`, `timetable.py` in the session scratchpad.
- Chapter text: `monograph/monograph.tex`, new `\section` after "Keeping without the heat".
- Exact statements: `monograph/thiele_machine_math_spec.tex`, new section before
  "What's shown, what's chosen, what's argued".
- Checks: `monograph/checks/ch22_toll.py` (Python, prints `failures: N`) and
  `monograph/checks/ch22_toll*.v` (Coq, compiles with `coqc -Q minimal Minimal`, closed under
  the global context). The existing `ch22_*` checks belong to the ledger chapter and move to
  `ch23_*` with the renumbering.
- Ledger rows: the longtable in the ledger chapter; every row mirrored in
  `monograph/checks/proof_map.md` (test: `tests/test_book_ledger.py`).
- Renumbering: every "chapter twenty-two" that means the ledger becomes "twenty-three", and
  the later chapters shift too (book, README, THIELE_MACHINE.txt, TECHNICAL_DISCLOSURE.md,
  docs/REPRODUCTION.md, proof_map.md, tests, check docstrings, bibliography subsections,
  prior-work map rows, the assumptions appendix).

## How to resume

Read this file, then the "Status" section. Do the next unfinished phase. Verify (run the
chapter check, compile the Coq file, build the book with `monograph/build_monograph.sh` when
the text changes, run `pytest tests/test_book_ledger.py tests/test_book_checks.py -q`).
Commit on branch `ccr-56ab2f4d-9tpsxv` and push. Update "Status" here before ending the turn.

## Status

- [x] Phase 0. Reconnaissance of the book, the checks, the tests, the Coq layout. Toolchain
      installed in the container: Coq 8.18.0, pdflatex, pdftotext.
- [x] Literature survey and Wirth-Zhang verification done by background agents; see below.
- [x] Phase 1a. Exhaustive search confirms N_max(S, M) = 2^S - 1 + M 2^(S-2) for S = 2..5 and
      every merge budget tested (S=2: M<=6, S=3: M<=6, S=4: M<=5, S=5: M<=2), no cap hit.
- [~] Phase 1b. Proof of the space-merge law on paper. Lower bound: the strategy (reach the
      terminal configuration, merge its leftmost pebble, the rest is the terminal configuration of
      S-2 pebbles beside a new anchor, undo it, play the S-1 game from the anchor; each merge moves
      the anchor by 2^(S-2)). Upper bound, by a potential on configurations:
      a removal order numbers the pebbles f..S-1 (f = free pebbles); the witness of a pebble is the
      nearest pebble to its left that is removed later (or the origin); its cost is
      ceil((distance - 2^number)/2^(S-2)), clamped at 0; sigma_W(C) = least total cost over orders.
      Checked exhaustively (S = 3, 4): sigma_W never exceeds the true merge cost of a reachable
      configuration, is constant on reversible classes, and rises by at most 1 under any merge.
      Proved on paper: placing a pebble beside a present one never raises sigma_W (give it the
      lowest number); removing any pebble raises sigma_W by at most 1 (its right neighbour inherits
      its number and its witness; the extra distance is at most 2^(S-2)); the witness chain from the
      rightmost pebble gives max C <= 2^S - 1 + sigma_W * 2^(S-2). Still to write: that removing a
      pebble whose left neighbour is present never raises sigma_W (the lowest-number lemma, true in
      every tested case; proved when the neighbour is removed later in the optimal order, the other
      case under study).
- [x] Phase 1c. `monograph/checks/ch22_toll.v` (1,504 lines, standard library only, 27 Print Assumptions all closed): the game as an inductive relation; the strategy for every S and M (`space_merge_lower_bound`); the time floor (`time_lower_bound`); the linear-time ceiling for every S and M by a potential, frontier plus tri(S minus stuck pebbles) minus the final run, which a merge raises by at most S - 1 (`linear_time_ceiling`), and the schedule (`linear_time_schedule`, `linear_time_law`); the exact space-merge law for two, three and four pennies by a checked closed certificate (`space_merge_upper_bound_by_certificate`, `space_merge_law_*_pebbles`). Missing in Coq: the general ceiling of the space-merge law (depends on the unplace lemma) and the path projection (requested from the agent).
- [~] Phase 1b remainder (left open, documented exactly in the spec as Lemma spec:open-case and Remark spec:c-status). The first proof agent (2h 20m) did not close fact (c) but reduced it cleanly: sigma is the value of a removal game (remove pebbles one at a time; a removal costs its gap's excess over 2^(S - pebbles left); the allowance doubles each step); with exact excess instead of ceilings the induction on |C| proves (c) in every case except one, Lemma spec:open-case (an optimal order never needs to begin with x's left neighbour when that neighbour's gap exceeds twice the allowance). Exhaustive evidence: the case never occurs for S = 4 (to 22), 5 (to 17), 6 (to 13); (c) itself holds for S <= 6 (exact-excess check in C: `sigw_real`). The chapter, the spec (theorem kind, Lemma, Remark on where (c) stands) and ledger rows T3 and T5 now say exactly this. Second proof agent (09:40): the stated Lemma B is FALSE for non-free x (S = 5, pennies 3, 8, 11, 19: x = 11 with gap 3 > A = 2, l = 8 with gap 5; the only optimal first move is l); for free x no failure was found. Corrected reduction: the strengthened fact C' (sigma(C minus x) <= sigma(C) + (g(x) - A)^+ for g(x) < 2A) holds in every test; the induction settles every first move except a forced costly left neighbour; there, running the optimal order with l in x's role gives sigma(C minus x) <= sigma(C) - (g(l) - A) + g(x) N, with N the number of removals of x's current right neighbour before x; so the open statement is (R**): in that case some optimal order has N <= 1 (always N = 1 in 34 exhaustive instances for S = 5 to position 28 and ~300 random ones). Spec Lemma spec:open-case and Remark spec:c-status rewritten accordingly; chapter sentence adjusted. Third agent (09:50): no closed form (optimal orders take many shapes; greedy rules fail on most cores). Rigorous reduction: for every allowance sequence that at least doubles, GL follows by induction from one hard-case lemma HC: an optimal order defeating the induction has a rigid shape (all pennies left of x removed right to left, then the single penny right of x, then x last, with x's gap above the allowance at every intermediate step), and HC' says putting x first is also optimal for such an order; verified for hundreds of hard optimal orders over several allowance sequences, zero failures; non-optimal orders of that shape can violate it, so optimality is essential. Also observed, unproved: the triangle inequality sigma(C minus x) <= sigma(C) + c_C(x) for every x. Spec remark updated with one sentence. Fourth agent (09:58): HC' PROVED for the rigid shape, for every k and every doubling allowance sequence, without using hardness: compare sigma with Phi_j = (x, l_1..l_{j-1}, l_{j+1}..l_k, r, l_j); optimality gives (O_j): sum_{i<j} d_i + (g_j - alpha_j)^+ <= G_j; induction on j with h + alpha_1 + ... + alpha_{j-1} <= alpha_j gives g_j <= 2 alpha_j <= alpha_{j+1}; hence sum d_i >= (x - alpha_{k+1})^+ >= R (case split on x >= alpha_m). I checked the algebra by hand; it is correct. Remaining link: that an optimal hard order (x last, x never free at an intermediate step) has the rigid shape (one pebble right of x; L removed right to left, then r, then x), observed in every search, unproved. Fifth agent (10:10): with sigma any order removing x last and x free, Lemma A: if no left removal has gap above twice its allowance, C1 (x first) costs no more; Lemma S: in a hard order every removal before the first such 'big' left removal (slot t) is a chain removal (x's current left neighbour), so no right penny goes before slot t; Lemma B: with K the number of removals of x's current right neighbour after slot t, Phi = (x, sigma without l_t, l_t) costs no more when g_t - 2 alpha_t >= (K - 1) X_t, in particular when K <= 1. So GL is proved whenever at most one penny lies right of x, or some optimal order has K <= 1. OPEN: an optimal hard order with K >= 2 and sum over those removals of [(gamma_j + X_t - alpha_j)^+ - (gamma_j - alpha_j)^+] > X_t + g_t - 2 alpha_t. Hardness alone does not exclude it (alpha = (1,2,4,8,16), D = {6,8,9,13,17}, x = 9, sigma = (8,6,13,17,9) is hard and beats C1 and every Phi, but is not optimal); global optimality must be used, most naturally by proving the shape lemma (every optimal hard order is (l_1..l_k, r, x) with a single right penny), which every search confirms (m <= 5 exhaustively to N = 40; m = 6 to N = 34). Scripts in research/shape/. Spec remark updated. Sixth agent (10:35): Lemma P proved: for any order removing x last, moving x's right neighbour r_1 (at slot s, gap d) to the end and x to the front changes the cost by an exact identity whose only possibly negative term is L = (r_1 - alpha_m)^+ - (x - alpha_m)^+ - (d - alpha_s)^+; so GL holds whenever some optimal order has L <= 0, in particular whenever r_1 <= alpha_m. Remaining: every right penny beyond alpha_m, x > alpha_m - alpha_s, K >= 2, and both exact inequalities (Lemma B's and Lemma P's) failing at once; none found, exhaustively for m <= 6 to N = 40 and at random to m = 8. Conjecture Q (for every x-last order some single penny moved last after x first costs no more) implies GL, held in every test, and is proved by induction except when the first removal is x's left neighbour with h + g_1 > alpha_2. Three counterexamples show no argument without global optimality and no fixed choice of the moved penny can close it. Scripts in research/final/. Close-out: two attempts since 10:00 UTC made; finalizing with the honest wording. Earlier: the three-construction case split (x first and shift; x first with the first costly chain pebble moved to x's slot; the right neighbour inherits x's slot) covers every optimal order for S = 4 (22,947 cases) and S = 5 (148,052 cases).
- [x] Phase 2. Time (the staircase between the walls stays found by search). Exact tables T_min(N, S, M) (moves = placements + removals, a merge is a
      removal) computed by breadth-first search in C for S <= 5 (all M up to the cap) and S = 6
      (M <= 1, 128-bit masks). Structure: T_min is piecewise linear in N with per-square costs
      2, 4, 6, ..., 2(S-1). Found and proved on paper: T >= 2N - S always (N placements, N - S
      removals), and T_min(N, S, M) = 2N - S exactly when N <= S(S+1)/2 + (S-1) M. Proof of the
      ceiling: at pace 2 every square is placed once and never again; when the frontier reaches a
      pebble that survives to the end, every square of the gap behind it not yet removed is on the
      board together with the earlier survivors, so the i-th gap is at most S - i plus what merges
      bought; a gap's early removals form runs, each run's right neighbour loses its predecessor for
      good and must be merged later, and each reversible sub-run has at most S - i - 1 squares. So
      N <= sum_i (S - i) + (S - 1) M. The schedule with gaps S + (S-1)M, S-1, ..., 1 reaches it.
      Corollary (forced merge rate): a chain of N steps at Turing's pace with S pebbles needs
      M >= ceil((N - S(S+1)/2)/(S-1)) merges, one merge per S - 1 steps asymptotically; with
      S ~ sqrt(2N) pebbles none. The zone ends for higher paces are tabulated (end of pace 4:
      C(S+1,3) + S + (C(S-1,2)+1) M for S = 4, 5, 6) and left as found by search, not proved.
- [x] Phase 3. Graphs (projection proved in Coq: a_path_plays_the_strip and its corollaries). Projection lemma (proved on paper): a play on any dependency graph with a
      directed path of N steps, read on that path alone, is a play of the chain game with no more
      pebbles and no more merges, so both chain laws bound every computation with a long dependency
      path (hash chains, iterated maps, counters). Search on the 8-point FFT (24 internal nodes) and
      bitonic sorters: four pebbles already pebble every FFT output once with no merge; holding all
      eight outputs together is impossible with nine pebbles however many merges; these graphs are
      wide and shallow and the chain law says nothing about them, which the chapter states plainly.
      Energy: Demaine, Lynch, Mirano and Tyagi charge the bits an instruction destroys; a merge of a
      w-bit register destroys w bits, so the chain laws give w times the least merges, and under
      chapter 20's premise kT ln 2 per bit.
- [x] Phase 4a. Chapter written and inserted after chapter 21 as chapter 22 (`\section{Time, space and the toll}`), with the penny-strip figure `monograph/figs/ch22-pennies.tex`; the book builds (one pass, 417 pages).
- [~] Phase 4b. Math-spec section inserted before the ledger section and building (64 pages); drafted from `chapter/spec22.tex`: the game, the wall with marks (strategy and ceiling by the credit certificate, with fact (c), unplacing beside a held square never raises the credit, awaiting its proof), Turing's pace, the wall at that pace with the gap proof and the schedule, the projection to any graph, energy. Fact (c)'s proof is the one open item, marked `%% LEMMA C PROOF` in the spec source.
- [~] Phase 5. Renumbering done (ledger is chapter 23 everywhere; its checks are `ch23_*`); README and THIELE_MACHINE.txt bullets, bibliography entries (Knill, Kralovic, Li-Tromp-Vitanyi, Thumann-Soloveichik, Yokoyama), prior-work row, credits item, conditions appendix item and vocabulary entry added. Ledger rows and proof-map rows wait for the Coq theorem names.
- [x] Phase 6. Wirth and Zhang Corollary 2.9 note corrected in the bibliography and the math spec; Wirth 2018, Muratori and Savare 2020 and Li, Junge and LaRacuente 2020 added to the chapter 21 bibliography.
- [x] Phase 7. Final: full suite and full build run on the final state (see the session state below); scheduled task disabled. Earlier: full suite on the committed state: 611 passed, 0 failed (the earlier single failure was the waiver ratchet for the new Coq check, fixed by listing it). Book 427 pages and spec 64 pages build with no overfull line. Remaining: the lemma's outcome, a last full suite run, final rebuild, disable the scheduled task.

## Findings from the literature (background survey, verified against the texts)

- Li, Tromp and Vitanyi 1998 (Physica D 120, 168-176; arXiv quant-ph/9703009) use exactly this
  chapter's rules (node 0 permanently pebbled, place or remove node i only with i-1 pebbled).
  Their Corollary 1 characterises the configurations reachable without merges (pebbles numbered
  f..n-1 so that pebble i has a higher-numbered pebble or the origin within 2^i to its left) and
  their Corollary 2 is the ceiling 2^n - 1. Their m-erasure game (also Li and Vitanyi 1996,
  Proc. R. Soc. A 452, 769-789) gives a strategy with S pebbles and M erasures reaching
  (M+1) 2^(S-2) and proves no ceiling with erasures. Nothing in print states
  N_max(S, M) = 2^S - 1 + M 2^(S-2).
- Bennett 1989 (SIAM J. Comput. 18, 766-776) reaches 2^S - 1 in (3^S - 1)/2 moves; that is not
  time-optimal from S = 4 on. Knill 1995 (arXiv math/9508218) gives the exact recursion for the
  cheapest clean reach and Yokoyama 2026 (arXiv 2609.15062) the growth exponent
  n^(1.3317...) for the space-optimal case. So "Bennett's N^1.585" is Bennett's strategy, not
  the optimum, and the chapter must say so.
- Kralovic 2004 (RAIRO 38, 137-161): with time at most 2^k n a chain of length C(p, k) has a
  clean reversible computation with p pebbles, so O(n^(1/k)) pebbles give linear time with no
  merges. The forced-merge theorem must therefore be a three-way statement in S, T and M.
- Thumann and Soloveichik 2026 (arXiv 2610.24435) price erasures (lambda each) in a clean-finish
  game and give an exact recurrence for the cheapest schedule; no closed form for the fewest
  erasures, no reach law. Nearest prior work; cite it.
- Demaine, Lynch, Mirano and Tyagi 2016 pose lower bounds as the major open direction and list
  the FFT among algorithms to study; they give no FFT algorithm.

## Wirth and Zhang (background verification, read from the arXiv texts)

Corollary 2.9 of arXiv:2007.13506 v2 rests on Wirth arXiv:1808.05419 Theorem 7.12 (via Theorem
6.26), on Muratori and Savare, J. Funct. Anal. 278 (2020) Theorem 3.5, and on Li, Junge and
LaRacuente arXiv:2006.14578 Lemma 2.15. Theorem 5.1 holds for every operator mean, so the
logarithmic mean is regular by Wirth's Proposition 6.12. Corollary 2.9 gives the modified
log-Sobolev inequality with constant 2K; the step to entropy decay at rate 2K is Gao, Junge and
LaRacuente's Proposition 2.7 (Ann. Henri Poincare 21 (2020) 3409-3478, DOI
10.1007/s00023-020-00947-9). With K = 1 and e^(-t) = 1 - 2p the per-layer factor is (1-2p)^2.
Their Lemma 2.6 alone gives only the factor (1 - 2p). The bibliography note and the math-spec
sentence must be corrected accordingly (phase 6).

## Decisions

- Formal checks are in Coq, matching the repository (there is no Lean here).
- Time T counts every move, placements and removals alike, a merge included. Placement-only
  counts are tabulated too for comparison.
- The chapter is inserted as chapter 22 and the ledger renumbered to 23.

## Close-out bookkeeping

The hourly task now carries the close-out procedure. Attempts on HC' launched since 10:00 UTC: 2, the fifth (shape lemma) and the sixth (final; shape lemma with Lemmas A, S, B in hand) (the fourth agent was launched at 09:29 UTC with the sharpened brief: the hard optimal order has the rigid shape l_1, ..., l_k, r, x; prove that x, l_1, ..., l_k, r costs no more, using optimality against alternative orders and the hardness inequalities; false without optimality). Fully proved wording to restore if HC' is proved: chapter sentence 'the math spec shows the credit never has to grow either'; T3 kind 'shown; the strategy for every S and M, the ceiling argued in the math spec through the credit certificate, proved in Coq for up to four pennies and checked by search for up to six'; T5 kind 'argued in the math spec; all three facts checked by machine on every configuration with up to six pennies on a short strip'.

## Session state

At 09:14 UTC: served model claude-fable-5-1; five-hour window at 45 percent and rising about half a percent a minute while two Opus proof agents run (they draw on the same account window; it resets at about 12:58 UTC); seven-day window at 22 percent; this session's context at 82 percent of its window, so a summary may replace the conversation and this file is the record. Rule for the next turn: if the five-hour window passes 85 percent, stop the proof agents (TaskStop) and keep the remaining budget for the close-out: final rebuild, final commit, disable the scheduled task, recap. The close-out itself needs little.

At 08:50 UTC

Served model claude-fable-5-1 throughout; five-hour window at 32 percent, seven-day at 20 percent, no fallback. Full test suite running in the background; the removal-lemma agent still working.

## Final state (10:40 UTC)

Proved on the page and in Coq for every S and M: the strategy (the wall with marks is reached), the time floor 2N - S, the wall at Turing's pace S(S+1)/2 + (S-1)M in both directions, the projection onto any directed path. Proved in Coq for S = 2, 3, 4 and checked by search for S <= 6: the exact wall with marks. Argued for every S up to one structural statement about optimal removal orders (Lemma spec:open-case, Remark spec:c-status): the ceiling of the wall with marks. Found by search, not proved: the staircase of ticks between the walls; the eight-point FFT and bitonic-sorter numbers. Six independent proof attempts on the open statement are summarised above; the scratchpad directories research/opus2, structural, hcp, shape, final hold their scripts (not committed).

## The ceiling closed (2 December 2026)

The author supplied a proof of the ceiling of the wall with marks for every S of two or more and
every M, by a potential rather than by removal orders. Read a board from its farthest penny down
with p pennies in hand; a penny is pinned when the pennies below it, with p - 1, cannot reach the
square on its left for free; the free reach is 2^p - 1 with nothing pinned and c + 2^(p - q) - 1
with q pinned, the highest on c. The wall number W_S is 2^S - 1 (nothing pinned), c + 2^(S-1) - 1
(one pinned), max(2^S - 1, c + 2^(S-2) - 1) (two or more). Four lemmas: the definition read off;
one more penny reaches at least 2^(p - q) farther and pins no more; a penny beside a held square
changes neither the pinned set nor the free reach; removing any one penny raises W_S by at most
2^(S-2). So W_S starts at 2^S - 1, free moves leave it, a merge adds at most 2^(S-2), and every
penny is at or below it.

Checked before it went in: each lemma read case by case; an independent exhaustive check of all
four lemmas on every board of up to five pennies across the wall (1,550,201 boards for S = 5, zero
failures; the script is `potential/verify.py` in the session scratchpad, not committed); then the
Coq proof.

In the repository: `monograph/checks/ch22_toll.v` Part 10 (`pinned`, `free_reach`, `wall`,
`free_reach_grows`, `free_reach_covers`, `a_free_pebble_pins_nothing`,
`a_removal_moves_the_wall_one_step`, `a_move_moves_the_wall_by_its_toll`,
`space_merge_upper_bound`, `space_merge_law`, `merges_needed`, `one_pebble_reaches_one_square`)
and `a_path_inherits_the_wall` in the projection part; all closed under the global context.
`monograph/checks/ch22_toll.py` checks the three facts about the wall number on every board of up
to four pennies and on random boards of five to eight, and that the free reach is what a search of
the merge-free game finds. The math spec states the definition and Lemmas spec:pin-basic,
spec:pin-grow, spec:pin-free, spec:pin-merge and proves Theorem spec:wall in full; the lemma and
remark about removal orders are gone from it, since the theorem no longer needs them. The chapter,
ledger rows T2 to T5 and T10, the proof map, the README and THIELE_MACHINE.txt say the law is
proved for every S and M.

The statement about removal orders that the six attempts above worked on (sigma never rises when
a free penny comes off) is not implied by the ceiling and stays unproved; nothing in the book
depends on it. Still found by search and not proved: the staircase of ticks between the walls, and
the fast Fourier transform and sorter numbers.

## After the ceiling (2 December 2026)

Proved and added, Part 11 of `ch22_toll.v` and Proposition spec:pin-normal: free moves never
change the pinned pennies (`free_moves_keep_the_pinned_pebbles`); every board walks to its pinned
pennies by free moves (`every_board_walks_to_its_pinned_pebbles`); two boards are joined by free
moves exactly when their pinned pennies agree (`the_pinned_pebbles_name_the_class`, with
`boards_reached_for_free_have_no_pinned_pebble` for the empty board); the free reach is the exact
merge-free reach (`the_free_reach_is_exact`). Ledger row T13.

Corrected: the chapter, the spec remark and ledger row T9 said the last square before the wall
costs 2(S - 1) ticks. That holds for three and four pennies only. The search gives, with no marks,
cost per square 2, 4, 6, ... by twos, never falling: S = 5: to 15, 25, 28, 30, 31; S = 6: to 21,
41, 47, 56, 60, 62, 63; last square 4, 6, 10, 14 ticks for S = 3, 4, 5, 6. The four-tick stretch
ends at C(S+1, 3) + S + (C(S-1, 2) + 1) M in every case searched; no formula is known for the
later stretches. `ch22_toll.py` now checks that the cost never falls, the four-tick formula for
S <= 4 with marks, and the five-penny staircase.

Still open: the staircase between the walls (no formula past the four-tick stretch, no proof of
any of it); a law for wide graphs. Not in the book and worth a decision by the author: an in-place
fast Fourier transform in exact arithmetic is made of invertible steps and forgets nothing, so the
penny game overcharges it; a sort forgets which of N! orders came in, log2(N!) bits by counting.


## The staircase: a candidate exact law (2 December 2026)

Write C(n, S) for the fewest ticks that take the empty board to the board {n} alone with S pennies
and no marks, and R(n, S) for the fewest ticks to hold square n. Candidate recursion (the clean
half is Knill's 1995 recursion for Bennett's pebble game):

    C(1, S) = 1;   C(n, S) = min over 1 <= m < n of C(m, S) + C(n - m, S - 1) + C(m, S - 1)
    R(0, S) = 0;   R(n, S) = min over 1 <= m <= n of C(m, S) + R(n - m, S - 1)

Read as lists of cost per square, sorted: r^S = c^S together with r^(S-1), and
c^S = c^(S-1) together with the sums c^S_i + c^(S-1)_i for i up to 2^(S-2).
c^2 = {1,2}; c^3 = {1,2,2,4}; c^4 = {1,2,2,2,4,4,4,6}; c^5 = {1, 2 x4, 4 x6, 6 x2, 8 x2, 10}.

With marks: each mark buys one more copy of c^(S-1) with its single 1 raised to 2 (place a new
anchor above the old one with S - 1 pennies, cleanly, and lift the old anchor for one mark and one
tick). Candidate law: the fewest ticks to hold N with S pennies and M marks is the sum of the N
smallest entries of r^S together with M copies of that raised c^(S-1).

Checked so far: equals the exhaustive search for S <= 6 with no marks, and by hand for
(S, M) = (4, 1) at 48 ticks and (5, 2) at 161 ticks. Predicted, unsearched: S = 7 costs
1 x7, 2 x21, 4 x35, 6 x10, 8 x25, 10 x10, 12 x7, 14 x6, 18 x3, 20 x2, 22 x1.
Script: scratchpad stair/law.py (to be moved into ch22_toll.py once settled).

### The candidate law holds on everything searched, and a proof on paper

Searches run: up to five pennies with up to four marks, six pennies with up to two marks, seven
pennies with no marks (427,562,462 boards; the formula was written down before that search and
matched all 127 squares, 833 ticks at the wall). The search, the recursion and the price list agree
everywhere, for holding a square and for ending on one penny alone.

Recursion form. F = Knill's function (C above), G = the reach function (R above), and

    K(a, S, M) = min of F(a0, S) + sum over j <= k of (F(g_j, S-1) + 1),  k <= M, a0 + sum g_j = a
    H(n, S, M) = min over a of K(a, S, M) + G(n - a, S - 1)

K = fewest ticks to end on {a} alone, H = fewest ticks to hold n.

Proof of the floor (to be written in full in the math spec):
1. Knill's theorem for F, made rigorous by induction on the length of the play. Take a shortest
   play to {n}: no board repeats, no penny above n, last move lifts square 1. Let mu(t) be the
   lowest penny at tick t, m the largest value mu takes before the end, t_m the last tick it takes
   it. Low squares 1..m, high squares above. The high part never has S pennies, so the high moves
   are a play to {n - m} with S - 1 pennies. The low moves up to t_m are a play to {m}. The low
   moves after t_m, run backwards, are a play to {m}, and with S - 1 pennies provided some high
   penny is down the whole time after t_m. If the high part were empty at some later tick t', the
   high moves before t' could be dropped (shorter play), and with none before t' the board at t_m
   is {m} alone, entered from {1, m} and left to {1, m}: a repeat.
2. Reach: m = largest lowest penny over the whole play; low moves up to that tick are a play to
   {m} with S pennies; the high moves reach n - m with S - 1. No shortest-play argument needed.
3. With marks, K: same split. If a low merge falls after t_m: K(m,S,M1) + 1 + K(a-m,S-1,MH).
   If none after but one before: the low moves after t_m are a clean play from {m} to nothing,
   at least F(m, S) ticks, and K(m,S,M1) + F(m,S) + K(a-m,S-1,MH) is no better than placing m
   cleanly and spending one mark to lift it. If no low merge at all: step 1 word for word.
   In each case the sum is at least K(a, S, M) by F(n, S) <= F(n, S-1) and the recursion.
4. With marks, H: step 2 with K in place of F; a merge spent high up buys a list for S - 2
   pennies, never better than one for S - 1.
5. Price list: F(., S) is convex in n, by induction on n from the recursion (the n-th price is
   the n-th smallest of the merged list), so each minimum over splits is a sum of cheapest prices.

### The time law proved in Coq (2 December 2026)

`monograph/checks/ch22_toll.v`, Parts 13 to 15 (the projection part is now Part 16). The recipe is
four relations: `cost n p t` (one pebble alone on n, p pebbles, no merge), `hold r p t` (square r
held, no merge), `kcost a p M t` (one pebble alone on a, M merges), `hcost n p M t` (square n held,
M merges). Floor: `one_pebble_alone_costs_the_recipe`, `holding_a_square_costs_the_recipe`.
Recipe played: `the_recipe_can_be_played`, `the_hold_recipe_can_be_played`,
`the_merge_recipe_can_be_played`, `the_toll_recipe_can_be_played`. Both in one statement:
`time_space_merge_law`; with no merges and one pebble left: `knill_recursion`. On a path of a
graph: `a_path_inherits_the_time_law`. All closed under the global context (58 audited statements).

Tools of the proof: `lowb`/`lowm` and `highb`/`highm` (the board and the moves at or below a
square j, and above it moved down by j), `play_low`, `play_high`, `play_tight` (a play whose boards
never hold more than q pebbles is a play with q pebbles), `trace_split`, `play_above`,
`play_under`.

Not in Coq: the price-list form (convexity of the recipe in n). It is proved in the math spec
(Proposition "The price list") and checked by the Python check against the recipe and the search.

### The write-up, and the wide graphs (2 December 2026)

Math spec: Definition "The recipe", Lemma "Cutting a play at a square", Theorem "One penny
alone", Theorem "The time law", Proposition "The price list", Proposition "Two graphs without a
long path". Knill's paper was read again for the credit: his Theorem 2.1 is the one-penny theorem
without marks, with the same cut at the lowest square, and his Lemma 2.5 is the rule that builds
one price list. The marks, the run that only reaches its square, the full list with both walls as
its ends, and the Coq proof are the additions here.

Chapter: two new subsections, "Every speed in between" and "The price list", and the paragraph
on the transform and the sorter rewritten as "Where the toll comes from the job". The earlier
text cited a search on the eight-point transform that was not in the committed check; the check
now plays that game (three pennies reach no output, four reach each with no mark, ten hold all
eight with no mark by an explicit schedule, nine cannot by counting).

Wide graphs, what is established:
- A butterfly (a, b) -> (a + w b, a - w b) is one-to-one wherever 2w has an inverse, so the
  transform in place takes n registers, (n/2) log2 n steps and no merge. Coq:
  `a_butterfly_forgets_nothing` (over Z). Python: modulo 5 and 17, against the definition.
- On integers modulo 2^k the plain butterfly is exactly two-to-one (`a_wraparound_butterfly_merges`
  for the collision), and the n-register transform is exactly 2^((n/2) log2 n)-to-one for
  2^k >= n, by the Smith form of the Sylvester matrix: diag(1, 2) tensored d times.
- A chain of c steps each at most two-to-one is at most 2^c-to-one (`a_chain_of_halvings`); a
  comparator on a row is at most two-to-one (`a_comparator_on_a_row_merges_two`); the n! orders are
  built and counted (`orders_of`, `length_orders`, `nodup_orders`); so a sorting network has
  n! <= 2^c (`a_sorting_network_has_the_halvings`). Python runs networks of 5, 6, 19 and 24
  comparators on every order of four and eight keys.

Numbers added to the check: six pennies to square 60 take 264, 198, 172, 162, 152, 142, 132, 122,
114 ticks with 0 to 8 marks; a million links in ten registers at 2, 3, 4, 6, 10 ticks a link
need 111105, 55549, 22467, 11232, 5646 merges, and 3903 at any pace, where the fastest run is
14,979,728 ticks.

Open after this: the game with marks on graphs that are neither chains nor made of steps that
can be undone in place (trees, grids). Deciding the fewest pebbles for a general graph is
PSPACE-complete even without marks (Chan, Lauria, Nordstrom, Vinyals, FOCS 2015).

### The price list proved in Coq (2 December 2026)

`monograph/checks/ch22_toll.v`, Part 18 (Part 17 holds the transform and the sorter). `psum` is
the sum of a prefix, `rising` a list that never falls, `mrg` the sorted merge of two lists, with
`mrg_cheapest` (any m and r prices off the two fronts cost at least the m + r cheapest together)
and `mrg_split` (the n cheapest are prefixes of the two). `grow` builds the list for one more
penny from the list before it by picking, at each step, the cheaper of the next unused price and
the next waiting sum; `grow_spec` proves the result rising and a rearrangement of the old list
with the term-by-term sums, and `grow_shape` reads off its head, its length and the equation
`c = mrg (zipadd c A) A`.

Lists: `prices s` (one penny alone, s pennies), `hprices p` (hold), `kprices p M` (one penny
alone, M marks), `tprices p M` (the whole list). Theorems: `one_penny_alone_pays_the_prices` and
`the_prices_leave_one_penny_alone` (Knill's lemma, both ways), `the_fewest_ticks_are_the_cheapest_prices`
(with `time_space_merge_law`: no play is faster than the n cheapest prices, and a play takes
exactly that), `the_price_list_is_the_lists_sorted_together`, `the_rule_that_builds_a_price_list`,
`the_price_list_is_as_long_as_the_wall` (length + 1 = 2^S + M 2^(S-2)),
`the_cheap_prices_are_the_wall_at_pace_two` (twice the count of prices up to 2 is
S(S+1) + 2M(S-1)), and `the_first_price_lists` (the lists for one to four pennies, computed).
`a_clean_finish_pays_its_own_prices` and `a_clean_finish_has_its_own_wall` do the same for a play
that must end with one penny alone: its list is the list for S pennies with one raised copy of the
list for S - 1 per mark, 2^(S-1) + M 2^(S-2) prices long.
77 audited statements, all closed under the global context. The count of prices equal to 4 is
proved in the math spec and checked in Python, not in Coq.

### Off the strip: trees, tables and rounded butterflies (3 December 2026)

The chapter's list of open items named a tree of hashes, a table filled in from its neighbours, a
formula for graphs in general, and the transform in floating point. Where each one stands:

- Any graph. `ch22_toll.v` Part 19: `any_graph_takes_two_ticks_a_node` (a play that reaches a goal
  takes at least 2N - S ticks, N the stored nodes the goal needs),
  `at_the_fastest_pace_every_node_is_placed_once`, `more_marks_never_hurt`,
  `more_pennies_never_hurt`. A formula for every graph is ruled out by the cited hardness theorems
  (math spec, Proposition spec:hard).
- The room a tree takes, in Coq. `ch22_toll.v` Part 20: `a_tree_takes_two_more_than_its_height` (no
  play reaches the root of the tree of height h with h + 1 pebbles, whatever its merges), by keeping
  one fact true of every board: some root-to-leaf path is open, or the board is full and every pebble
  is critical. `three_pebbles_do_the_smallest_tree` shows the bound is met at height one.
- A tree without a merge, in Coq. `ch22_toll.v` Part 21:
  `a_tree_is_done_without_a_merge_in_about_three_to_its_height` (for 6 <= h <= 133 a play from the
  empty board to the board [1] with h + 4 pebbles, no merge, at most 4 * 3^h moves),
  `a_tall_tree_is_done_in_this_many_moves` (at most 3^(h-6) (2375 + h)),
  `a_small_tree_is_done_without_a_merge` (heights 2 to 5, h + 3 pebbles),
  `the_first_trees_without_a_merge`, and the step itself, `a_spine_step_cleans_a_taller_tree` and
  `a_spine_step_with_its_chain`. 89 audited statements, all closed under the global context; the
  file compiles in about a minute.
- Trees and tables. Math spec: Proposition spec:anygraph, Proposition spec:fold (a tree folds onto
  the triangle of its height, a square onto the triangle in its corner, with no more pennies, marks
  or ticks), Theorem spec:wide-room (h + 2 pennies for a tree or triangle and n + 1 for a square whatever
  the marks, with proofs; exactly 2N - S ticks in that room with marks to burn; the cited exact room
  with no marks, h + 2 up to height four and h + 3 from five to 132). So all the marks save at most
  one penny of room on a tree and the rest of what they buy is time.
- Search. `monograph/checks/ch22_wide.py` searches the whole game on trees (boards taken up to
  swapping children) to height five, triangles to height five and squares to side five, plays out the
  marks-to-burn plays, checks the fold, and tests the any-graph laws on forty random graphs.
  Numbers from larger searches run while writing (C++ programs in the session scratchpad, not
  committed): tree of height five with seven pennies, ticks for 1 to 13 marks: 241, 183, 167, 155,
  145, 141, 137, 133, 129, 125, 123, 121, 119; with eight pennies, 0 to 9 marks: 190, 168, 156, 144,
  132, 128, 124, 122, 120, 118; with nine, 0 to 5: 161, 147, 135, 123, 119, 117. Tree of height six
  with eight pennies, 1 to 6 marks: 672, 508, 450, 404, 382, 366, and no play without a mark.
  Fewest marks at two ticks a node: height four 5, 2, 0 for six to eight pennies; height five 13, 9,
  5, 3, 2 for seven to eleven; height six 27 for eight. Triangles: height four 2, 0; height five 3,
  1, 0; height six 5, 3, 0.
- Guesses the searches refuted: 2^(h-1) - 3 for the marks at the fastest pace in the least room
  (fits heights three to five, fails at six); max(0, 3h + 2 - 2S) for triangles (fails at height
  six); any rule that assumes the best play finishes one branch before starting the next.
- Floating point. Math spec Proposition spec:rounding: the rounded butterfly forgets less than half
  a bit on numbers of a size and the whole smaller number once it is p + 2 places down; a step
  x += r(y) forgets nothing for any rounding r. Counted in `ch22_wide.py` for p = 3 to 8.
- A tree with no marks in its least room takes polynomially many ticks. Math spec Theorem
  spec:tree-poly: the play of Chan, Lauria, Nordström and Vinyals (their Lemma 5.5: down the right
  edge, each left subtree left with a pebble on its root, a Bennett climb, then undo) has length
  t(h) = 2 (t(h-1) + ... + t(k)) + 2 t(k) + s(h-k), which is at most 3^(h+1) (4/3)^(Delta(h)-1),
  under 3.29 * 3^h up to height 133, under 1.1 (N+1)^(log2 3) for N nodes, and at most N^2 always.
  Komarath, Sarma and Sawlani (arXiv 1604.05510, Theorem 17) bound a play of this shape by
  t(h) <= 2[t(h-1) + ... + t(log h + 1)] + (2h)^(3 log h), replace the bracket by h t(h-1), get
  n^(O(log log n)), and list first among their open problems whether O(n^k) steps are enough. The
  recursion summed exactly gives O(3^h) times their last term, so the answer is yes. A web search on
  3 December 2026 found no statement of this; the journal page could not be opened. Coq proves the
  play for every height up to 133 (Part 21 above). `ch22_wide.py` writes the play out and referees every move to height nine and evaluates the recursion and the
  bounds to height 300. Exact fewest ticks by search for the root left alone in the least room with
  no marks: 5, 17, 53, 155 for heights one to four (this play: 5, 21, 65, 199).
- What the last penny costs. Math spec Proposition spec:last-penny: mu(h), the fewest marks that
  reach the root of the tree of height h with h + 2 pennies, is 0 to height four, 1 at five and six,
  at least h - 5 from six up (mu(h) >= mu(h-1) + 1 for h >= 7), exactly h - 5 up to height 35, and
  at most h - 5 + ceil((h-35)/8) up to 133. Larger searches run while writing (C++, session
  scratchpad, not committed): all 605,664,915 boards of the tree of height seven that nine pennies
  and one mark can come to, the root placeable from none, so mu(7) = 2; a clean finish of the tree
  of height six takes exactly one mark with nine pennies and three with eight, which gives
  mu(h) <= h - 3 up to 133.
- The wall at the fastest pace, on a tree. Math spec Proposition spec:tree-pace: a play that places
  every node once with S pennies and M marks has N <= S(S+1)/2 + (S-1)M, the strip's count at
  Turing's pace, by sorting the nodes into clumps under the nodes that are never lifted or lifted for
  a mark. Fewest marks at 2N - S ticks from larger searches run while writing (C++, session
  scratchpad): height five, 13, 9, 5, 3, 2, 1, 0 for 7 to 13 pennies; height six, 27, 20, 14, 11, 9,
  8, 7, 5, 3, 1, 0 for 8 to 18; height seven, 54, 41, 32, 29, 26 for 9 to 13; height eight, 103 for
  10. Least room for the fastest pace with no marks: 3, 4, 6, 8, 13, 18 for heights one to six (26
  and 36 for seven and eight by a search over clumps). A helper also wrote out a recursion for the
  least-room column (continuing 193, 362, 680, 1291) with an argument that it is exact; that
  argument was not checked line by line and is not carried into the book. A play that finishes one
  branch before starting the next is not always cheapest: F(4,8) = 0 and F(6,12) = 9 need two
  branches worked in turn.
- What is pinned between bounds and not exact: the marks for the last penny past height 35 (h - 5 to
  h - 3), and the fewest ticks of a tall tree with no marks in its least room (between 2N - 1 and
  the play above). There is no single formula here for the fewest ticks of a tree at every number of
  pennies and marks; the search gives the number for any tree small enough to search.

## Correction, 4 December 2026

Phase 3 above says both chain laws "bound every computation with a long dependency path (hash chains,
iterated maps, counters)". That claims too much. The laws are laws of the penny game, where a register
holds one whole answer or nothing. A counter's step can be undone from its answer and needs none of it.
And a machine that adds a new answer into a register already holding another gets past the first wall:
two registers and one mark reach square 5, not 4 (monograph/checks/ch22_xor.v), and by search the wall
is the game's wall for one more mark than was paid, for two, three and four registers
(monograph/checks/ch22_xor.py, ch22_xor_search.cpp). The chapter, the ledger and the front pages now
say so.

## The mixing machine's wall with marks, 6 December 2026

The question the chapter left open is closed. With S registers, S at least 2, and M marks, M at least
1, a machine that adds answers into its registers holds no answer whole past
2^S - 1 + (M + 1) 2^(S-2), the game's wall for one more mark; the play already in the chapter gets
there, so that is its wall exactly. Math spec Theorem spec:mixing-exact, with Definition
spec:mix-walk, Lemmas spec:mix-read, spec:mix-whole, spec:mix-free, spec:mix-play, spec:mix-gap,
spec:mix-back and spec:mix-lone and Proposition spec:mix-normal. Not in Coq.

- The walk on a board. A board is read as the span of what the registers hold. From the farthest
  square back: a square is loose if what does not touch it, with one register fewer, reaches the
  square beside it, and then it is cleared; otherwise the vector carrying it is kept with its free
  squares cleared. What is kept is the frozen part. The free squares and the reach are read off the
  frozen part as for pinned pennies. A query never changes the frozen part, no whole answer is past
  the reach, and every board plays down to its frozen part. On boards of pennies this is the penny
  walk.
- No score. Every number read off a board alone that was tried as a potential failed on some board
  (the reach, the game's wall number on the lowest squares of the vectors, and closed forms built
  from the frozen part). The proof counts marks from the blank board and carries three facts: the
  reach is inside the wall, no square is more than one past it, and an anchor after m marks is at
  most (m + 3) 2^(S-2). A board is anchored when its frozen part has a whole answer on top and the
  rest washes out with all S registers.
- The two lemmas about a mark. If a mark leaves a board anchored at c, with c past 5 * 2^(S-2) and
  past everything frozen before the mark, the board before was anchored too (spec:mix-back), and if
  it was one whole answer alone on a then c <= a + 2^(S-2) (spec:mix-lone).
- Checks. monograph/checks/ch22_mixexact.py: every lemma on all boards in small strips (61,314
  boards) and on boards drawn at random up to six registers; frozen parts name the free classes
  exactly in two small strips; the three facts on every board reached with two registers and up to
  five marks and three and up to three (108,461 boards). monograph/checks/ch22_mixexact_search.cpp:
  three registers and up to four marks (279,482 boards in 6,444 classes), and 262,986 constructed
  marks for three, four and five registers. No failure; the anchor bound and the one-step bound are
  both met with equality.

## The mixing machine's wall in Coq, and the walk on the page, 6 December 2026

- Coq. monograph/checks/ch22_mixexact.v proves that no play of the mixing game passes the wall, for
  every S of two or more and every number of marks: no_whole_answer_past_the_mixing_wall, with
  mixing_wall_without_a_mark, mixing_wall_with_marks and marks_needed_to_hold_an_answer, and for the
  machine with S registers that may also add one register into another
  no_register_holds_an_answer_past_the_mixing_wall, machine_wall_with_erasures and
  machine_wall_without_an_erasure. Vectors are binary numbers, a board is a list in a standard form,
  and the game is stated as in the math spec's definition (query_at, play), with query_split proving
  the description of a query used in the proofs. The walk's lemmas are frozen_is_cleared,
  free_stays_free, free_vector_changes_nothing, one_more_register_lifts_the_reach,
  whole_answers_are_inside_the_reach and a_query_keeps_the_frozen_part; the two lemmas about a mark
  are an_anchored_board_comes_from_an_anchored_board and a_lone_pin_moves_one_step. The file does not
  play boards down. In place of that it proves free_squares_of_a_part_can_be_cleared, which gives
  one_more_register_reads_the_frozen_part. Closed under the global context; compiles in about half a
  minute.
- The play in Coq. The same file proves that the wall is reached, for every S of two or more and
  every M: the_mixing_wall_is_reached builds a run with M erasures that ends with the answer at the
  wall alone in a register, by Bennett's rung and ladder on registers (bennett_rung, tower_conn), the
  first erasure (first_mark) and the later ones (later_marks). It never adds one register into
  another. the_mixing_wall_is_exact states both halves together.
- An independent read of the math spec's walk lemmas, line by line and by programs written from the
  definition alone, found no false statement and no gap, and two omissions, now fixed: the
  definition of the walk used that the frozen part has no more dimensions or squares than the board
  before saying so, and the description of a query left out the query that leaves the board as it
  is.
- A second independent read, of the anchored boards, the two lemmas about a mark and the theorem,
  again line by line and by programs written from the definitions alone (every pair of a board and
  a hyperplane on up to twenty squares for two registers and eighteen for three, and the game
  searched through seven and eight marks), found no false statement and no gap, and three sentences
  to add, now added: why a play with exactly the least number of marks exists for every answer and
  not only at the walls; that the theorem is about machines that apply the step only to the input
  or to a register holding one answer; and a remark that said a rise of two marks' worth needs an
  anchored board, which is true only of the board after the mark and only past the first wall.
- The book. The walk's three things for a machine are now earned on the page, every case, at the
  end of the section. Ledger row T33 is shown.
- A third independent read, of that new passage sentence by sentence against the math spec and by
  a program written from the definition (every space on up to seven squares), found no wrong step,
  no missing case and no wrong number. It found the word ladder used for two lengths, the
  2^f - 1 squares a ladder climbs and the 2^f free squares after a penny, which made several
  sentences false as written, in the new passage and in the count of marks written the day before;
  three steps whose reason was not given where it was used; and a few sentences that could be read
  two ways. All fixed.
