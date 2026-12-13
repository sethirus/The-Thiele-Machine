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
