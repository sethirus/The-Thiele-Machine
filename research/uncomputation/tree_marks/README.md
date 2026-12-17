# Room, time and marks on trees

The [tree clocks](../tree-clock.md) give the least moves on complete binary trees with no marks. This study adds marks. A mark is the book's paid lift: lifting a held inner node while a child is missing costs one mark. Leaves are placed and lifted free, an inner node is placed or lifted free while both children are held, and every placement needs a free slot. For each height h, room S and budget e, the question is the least moves to reach the root and to clean it (only the root left).

Below, N = 2^(h+1) − 1 is the number of nodes. Count at most N slots since each node holds at most one penny. For the single node at height zero both jobs take one move in one slot. The formulas below use positive heights. Each result is marked **proved**, **computed** (exact search, so a machine proof for that case) or **conjectured**.

## Exact trade-offs (computed)

`pm4` searches boards up to swapping children. For each budget e it finds the least moves d_e to every board with at most e marks: a paid lift from the e − 1 table, then all free moves by breadth-first search. Listed as marks:moves, only where the time drops. The reach floor is 2N − S and the clean floor 2N − 1.

| h | S | reach | clean |
|---|---|---|---|
| 3 | 5 | 0:29, 1:25 | 1:41, 2:37, 3:33, 4:29 |
| 3 | 6 | 0:24 | 0:53, 1:37, 2:33, 3:31, 4:29 |
| 4 | 6 | 0:84, 1:68, 2:64, 3:60, 4:58, 5:56 | 1:115, 2:99, 3:83, 4:79, 5:75, 6:71, 7:67, 8:65, 9:63, 10:61 |
| 4 | 7 | 0:63, 1:59, 2:55 | 0:155, 1:97, 2:85, 3:75, 4:71, 5:67, 6:63, 7:61 |
| 5 | 7 | 1:241, 2:183, …, 13:119 | 3:271, 4:213, …, 18:125 |
| 5 | 8 | 0:190, 1:168, …, 9:118 | 0:429, 1:265, …, 14:125 |
| 6 | 8 | 1:672, 2:508, …, 27:246 | 3:753, 4:589, …, 33:253 |

The full frontiers for heights 2 to 6 and every room searched are in `frontiers.txt`, and the raw runs are in `out4/` and `outM/`. They agree with the existing search in `../algebraic/pebble_marks.cpp`, with the reach times the book gives (241, 183, 167; 190, 168, 156, 144), and with every zero-mark entry of the tree clocks. The fewest marks for the fastest reach at least room, 1, 5, 13 and 27 for heights 3 to 6, are the numbers in the book's row T27.

The book's height-six clean play with eight pennies and three marks takes 923 ticks. The [independent clock search](clocks.md) excludes every shorter finish than 753. [Here are the 753 toggles](ShortFoot.v) with the numbered play checked in Coq. The book uses the 923-tick play only as a foot for its constructions at the second jump, where the count of marks is what matters, so nothing it claims changes.

## Proved results

1. **Unlimited marks.** For S ≥ h + 2, reach takes exactly 2N − S moves and clean exactly 2N − 1. Below h + 2 nothing is possible. Every node is placed, at most S are held at the end, and for clean every node but the root is lifted. Ordinary black pebbling places each node once with peak h + 2, and omitting the last lift while fewer than S are held fills the final board by repetition. Only placements follow the omitted lift, so the new suffix peaks at its finish, within S. The peak itself can rise. For clean, remove every other penny after placing the root, paying for missing children when necessary.
2. **Parity and a full final board.** Clean takes 2N − 1 + 2X moves, where X counts re-placements. For S < N every optimal reach play ends with exactly S pennies, for any budget, so reach takes 2N − S + 2Y. If the final board weren't full, skipping the last lift (and the node's later re-placement) would be legal, shorter and no costlier. So every step down a frontier is even.
3. **Re-placement lemma.** Keep each node down from its first placement to its last lift. A play with X re-placements, room S and at most e marks becomes a play placing each node once, with the same finish, at most e marks and peak at most S + X. Extra pennies keep every move legal, a paid lift can only become free, and each gap adds one to the count. So X is at least the least peak of a place-once play with e marks, minus S. With no marks this gives reach ≥ 2N + 2T(h) − 3S, where T(h) is the least room meeting the reach floor: 116 at height 5 with 12 slots, which is exact, where the floor 2N − S gives 114.
4. **A gap bound over all times.** X ≥ Ψ_e(h, S), the least over sets P of at most e paid nodes of Σ over u in P and the root of (|K_P(u)| − S)⁺, where K_P(u) is u with the unpaid closures of its children. When u is placed, any missing member of its group must be placed more than once. Excluding each group's starting penny makes the chargeable sets disjoint. Ψ comes from a tree recursion (`psi.py`). It is exact in 115 of 215 finite clean rows, including every row at height 4 with at least 9 slots, and never wrong.
5. **When a few marks give the fastest clean.** The least peak of a place-once clean play with e marks is N for e = 0, 2^h + 1 for e = 1, 2^h − 1 for e = 2 and 2^(h−1) + 3 for e = 3 (h ≥ 3), with matching constructions. So clean in the floor time 2N − 1 needs no marks if S ≥ N, one if 2^h + 1 ≤ S < N, two if 2^h − 1 ≤ S ≤ 2^h, three if 2^(h−1) + 3 ≤ S ≤ 2^h − 2, and at least four below.
6. **One mark, exactly.** For every S, clean with one mark takes at least 2N − 1 + 2·max(0, 2^(h+1) − 2S, 2^h + 1 − S). A construction meets it whenever S is at least both the clean-floor threshold and the reach-floor threshold plus two, one height down. Compare this time with the unmarked clean formula at min(N, 2S − 1) slots, where the latter is attained. They agree except at S = 2^h. There the mark is two moves slower. For example, at height three with eight slots and one mark the minimum is 31. With fifteen slots and no mark it is 29. [The comparison](Frontier.v) checks both expressions and the length of the construction. [The board proof](gaps.md) covers all heights, with the two child time requirements stated explicitly.

## Laws found in the data

- **Clean with marks splits into blocks** (computed in all 175 positive budgets at heights 3 to 6, including four impossible finishes; [proved at full speed](cut_price.md#the-first-cut-at-full-speed), open in general). Clean_e(h, S) is the least over e₁ + e₂ = e − 1 of C_(e₁)(h − 1, S) + M_(e₂)(h − 1, S − 1, S − 1, S − 2) + 2. Clean the left child alone. The right subtree runs out and back in S − 1 slots, and at its midpoint the root is placed and one mark lifts the left child. With one mark this is C₀(h − 1, S) + 2R₀(h − 1, S − 1, S − 2) + 2. Against the unmarked formula of the tree clocks, the mark saves the left child's second clean and gives the right side's way back one more slot.
- **Reach with marks splits the same way** as without marks, exact at every marked row to height 4 and at most rows of heights 5 and 6. It fails at height 5 with 10 slots for one to three marks (128, 118, 116 against 130, 120, 118), where the best plays interleave the subtrees. [The three numbered visits and the general sharing test](turns.md) explain the difference.
- **Marks for the fastest clean.** Both proposed stock formulas fail. At height seven, 31 marks suffice with 15 places. At height eight, 60 suffice with 16 places even though the formula predicts 17 at a budget of 64. [Numbered counterexamples and the general proof](speed.md) give bounds for the minimum marks F at every height. For h + 2 ≤ S < N, we have 2^h ≤ S F ≤ 24 · 2^h. When S ≥ N no marks are needed.
- **Each extra mark saves no more than the one before**, in all 46 computed rows for reach and clean (conjectured in general).

## What marks buy

Marks never take reach below h + 2. From height 5 to 132 unmarked reach needs h + 3, so marks buy at most one slot for reach, at a cost of the mark floor (h − 5 marks for heights 6 to 35, from the paper). For clean they buy at most two. Near the floor time one re-placement is worth exactly one slot, and further down the trade-off is piecewise linear, with slope the number of paid nodes whose sets K exceed the room, as Ψ predicts. The open part is a proof of the two block laws at every height: they still use searched values one height down.

## Reproduce

```sh
python3 check_clocks.py                       # independent replay, all measured budgets
g++ -O2 -fopenmp -o pm4 pm4.cpp && ./pm4 4 8 3   # reach, clean and reach-with-at-most-k for e = 1..3
g++ -O2 -fopenmp -o pmM pmM.cpp                  # out-and-back loops M_e(k, a, b, c)
python3 frontier.py                              # frontiers.txt from out4/
python3 psi.py                                   # psi_vs_exact.txt
python3 h5large.py                               # h5_large_S_certified.txt
```

`testcrossed.py`, `testreach.py`, `testreach2.py` and `test1.py` test the block laws against the searched tables; `sat.py`, `satreach.py` and `shape.py` give the saturation counts and the place-once recursion.
