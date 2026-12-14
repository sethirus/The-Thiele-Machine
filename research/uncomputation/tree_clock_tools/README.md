# Tools behind the tree-clock results

These support the sections of [tree-clock.md](../tree-clock.md) on clean at least room and on the thresholds. Compile the C++ with `g++ -O3 -march=native -o NAME NAME.cpp`.

* `midtab K a b` prints M(K, a, b, c) for c = 1 … min(a, b): the least moves to go from empty to a board holding the root among at most c pennies in a slots and back to empty in b slots, by exact search on a height-K tree.
* `sw2 H S K clean|reach` gives the least clean or reach moves when play may switch between the two subtrees of the root at most K times (moves of the root don't count). Heights up to 5.
* `python3 thr4.py H CAP` runs the recursion for the least room at which the lower bounds are met, merging the subtrees' occupancy sequences in the order of Liu's hill–valley merge (`liu.py`).
* `python3 thrplay.py H CAP` writes an explicit play for that room; `verify_rf.py FILE H S` checks a reach play and `verify_clean.py FILE H S` checks the clean play built from it at room S.
* `reach_h6_s18.txt` (236 moves) and `reach_h7_s26.txt` (484 moves) are reach plays meeting 2N − S.

`proofs/` holds the mechanical checks of the reach split and clean formula proofs in [tree-clock.md](../tree-clock.md):

* `python3 proofs/normcheck.py H S N` runs the swap procedure of the one-switch proof on N random optimal reach plays and checks that every step is legal and keeps the length.
* `python3 proofs/cleancheck.py H S N` does the same for the two-switch normalization of optimal clean plays.
* `dag` builds the exact graph of optimal plays and prints the fewest switches and where the frozen penny sits; `single` and `tc_start` check reaches from a single starting penny; `mprime` computes both sides of the inequality (M′). Build `mprime` with `-I.` so it finds `mid_core.h`.

The direct proofs and the reduction to (N2) and (GD) use four more checks, built from `proofs/` with `g++ -O3 -march=native -o NAME NAME.cpp`:

* `lonepenny K` prints the least reach room of height K and the least room in which the root is reachable from a lone penny at each depth (fact (\*)); `lonepenny K S` only checks that no lone penny reaches the root in S slots. `lonepenny 5` takes seconds and `lonepenny 6 8` about a minute.
* `n2check K a` checks (N2) at height K with a = ρ(K) + 1: `n2check 2 5`, `n2check 3 6`, `n2check 4 7`, `n2check 5 9` (the last takes about a minute).
* `exceptional H S` gives the least exceptional clean play (the subtree that starts first fills all S slots and empties first after the root is placed): `exceptional 3 6`, `exceptional 4 7`, `exceptional 5 8` print 61, 161 and 467.
* `exbound K rho` evaluates the lower bound of step 6 for those plays at height K + 1: `exbound 2 4`, `exbound 3 5`, `exbound 4 6` print 55, 161 and 465.

The one- and two-penny forms, the per-board bounds of (N2), and the slot-value comparisons (built the same way from `proofs/`):

* `pairs K S0 S1` checks, on a height-K tree in every room from S0 to S1, that one penny costs C(i, S), two separate pennies cost the better sequential order, a leaf below a penny costs C(i, S) − 1, and two nested pennies cost at least C(i, S) − C(i′, S − 1); it also counts the nested boards where that bound is exact. `pairs 2 4 8` and `pairs 3 5 16` take seconds, `pairs 4 6 32` about six minutes, `pairs 5 8 11` about five.
* `n2parts K a` prints C, M, U and the defects D at height K, then for every board of one or two pennies checks its gap against the bound proved for its shape and lists the boards whose bound exceeds G = C(K, a) − C(K, a + 1): `n2parts 2 5`, `n2parts 3 6`, `n2parts 4 7` are instant, `n2parts 5 9` takes about a minute.
* `python3 proofs/slotvalues.py` checks (CM) and (CV) on every exactly known clean clock (heights 0 to 5, using the floors above the searched rooms), prints Δ(h, S), and checks (GD) at heights 2 to 7.

The slot-value analysis (where (CM) and (CV) are open, the solo lemma, and its failure at height 6), built from `proofs/` the same way (`pbfs` needs `-pthread`):

* `solo h s` (h ≤ 5) says whether some least clean play in s slots passes through one child of the root alone (SOLO), and gives the largest gap d_s(Z) − d_(s+1)(Z) over boards (Z, ∅) on least plays and the matching suffix gap, against Δ(h − 1, s). `for s in 5 6; do solo 2 $s; done`, `solo 3 6`, `solo 3 7`, `solo 4 7` … `solo 4 11` and `solo 5 9`, `solo 5 10` take seconds; `solo 5 11` about two minutes.
* `pbfs H S FROM TO` is the search of `tree_clock.cpp`, run on all cores and in chunks, from one board to several (`@FILE` reads one goal per line, `STOPLAST=1` stops when the last goal is found). `pbfs 6 10` gives 1,001 in about five minutes, and `pbfs 5 11 root child` gives 210, so SOLO(5, 11) fails (61 + 210 > 261).
* The height-6 check, run from `proofs/`:

  ```sh
  python3 gentargets.py 5 4 L > z6.txt; (cat z6.txt; echo empty) > g6.txt
  python3 gentargets.py 5 4 > z5.txt; (cat z5.txt; echo root) > g5.txt
  STOPLAST=1 ./pbfs 6 11 root @g6.txt > r6s11.out    # about an hour on four cores: C(6,11) = 783, child alone at 610
  for s in 11 12; do ./pbfs 5 $s empty @g5.txt > d5s$s.out; done
  python3 solo6.py r6s11.out d5s11.out d5s12.out      # 747 prefix boards on least plays, largest gap 4
  ```

  `gentargets.py K m [P]` lists the boards of a height-K tree with at most m pennies up to the swaps, with the prefix P on every path. The same three runs in 12 slots (`pbfs 6 12 root @g6.txt`, about four hours; `pbfs 5 12` and `pbfs 5 13`) give C(6, 12) = 723, the child alone at 536, and 1,122 prefix boards with largest gap 6. `pbfs` now expands each layer in chunks of 2^21 boards, so the 12-slot run stays under 5 GB. The outputs of all five runs and the goal files are kept in `proofs/h6runs/`; `cd proofs/h6runs; python3 ../solo6.py <(zcat r6s12.out.gz) <(zcat d5s12.out.gz) <(zcat d5s13.out.gz)` reproduces the 12-slot analysis without searching.
* `bconv K s0 s1` counts boards whose distance is not convex in the room: `bconv 3 5 9` (one board), `bconv 4 6 12`.
* `lbm h s0 s1` evaluates the lower bound from the split at the last time a subtree is empty: `lbm 4 7 11`, `lbm 5 9 11` (233, 217, 213 against 339, 295, 261).
* `wlist K rho` lists the boards holding the root among at most rho pennies reachable in rho slots, with their gaps between rho + 1 and rho + 2 slots: `wlist 2 4`, `wlist 3 5`, `wlist 4 6`; `wlist 6 9 0` counts the 197,617 at height 6.
* `python3 proofs/slotvalues.py` now also prints the rooms where (CM) and (CV) are not settled by the floors.

## When a play proves its own minimum

Give the player a fixed pile of pennies and allow no marks. Count one move
for a placement or a lift. There are two different finish lines. For a
visit we want a penny at the root. For a clean finish we want it there alone.

| Height | Places for visit | Moves | Places for clean finish | Moves | Visit with the clean stock |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 6 | 24 | 7 | 45 | 23 |
| 4 | 8 | 54 | 9 | 105 | 53 |
| 5 | 13 | 113 | 13 | 225 | 113 |
| 6 | 18 | 236 | 19 | 469 | 235 |
| 7 | 26 | 484 | 27 | 965 | 483 |

Each of the fourteen distinct entries for a given height, job and stock
meets its lower bound. The height-five visit appears twice.

A tree with N places needs at least N placements before we have its root.
With S pennies at least N − S lifts must already have occurred. That gives
2N − S moves. For a clean finish cut at the last placement of the root.
By then all N − 1 other places have been visited, with at most S − 1 still
occupied. The work before that placement took at least 2N − 1 − S moves.
Read the rest backwards with the root held. We must get both children
again, so the same count applies. The total is at least 4N − 1 − 2S.

Try height three. The 23 moves before placing the root use six places.
Reversing all 23 after placing the root uses seven and takes the clock to
47. The last lift removed a penny that nothing later needed out of the
way. Leave it down. The shorter outward walk still fits in six, as the
list confirms. Reverse those 22 moves with the root held and we finish
in 22 + 1 + 22 = 45. The extra place also lets us reach in 23.
At height five the original 112 moves already fit in twelve before we
place the root. No lift needs to be omitted.

[Fast.v](checked/Fast.v) gives the five outward lists before the root,
numbering from zero with children 2v + 1 and 2v + 2. Use the listed
prefix followed by zero for the first visit column. For the last two
columns omit the last lift at heights 3, 4, 6 and 7, at positions 22,
53, 233 and 482 counting from one. Follow the resulting prefix by zero
and, for the clean finish, by the reversed prefix. Check both children
before each move and count occupied places after it. The formal checker
may carry an upper bound on the count. A legal placement adds at most
one. On a lift the removed place together with all remaining occupied
places was present just before it. Subtracting one from the upper bound
is therefore safe. Start at zero.

Run `python3 research/uncomputation/tree_clock_tools/checked/check_fast.py`
from the project root. Run `python3 -m pytest -q tests/test_tree_mirrors.py`
to replay the Coq lists as sets and compare the two longest original
visits with the saved files. These calculations show sufficiency at the
stated stocks. Showing that a smaller stock misses its own floor requires
a separate proof.
