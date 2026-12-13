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
