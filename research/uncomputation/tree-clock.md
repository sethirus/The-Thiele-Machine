# Exact tree clocks

How many moves does the reversible pebble game need on a complete binary tree, for a given number of slots and no marks? The paper gives constructions and leaves the exact general tall-tree clock open. This note records exact answers for small trees, the bounds they meet, and one decomposition that holds at the least room.

A tree of height h has N = 2^(h+1) − 1 nodes. A leaf can be placed or lifted at any time. Any other node can be toggled while both its children are held. A placement needs a free slot. **Reach** means the root is first held, with any other pennies still down; this is the cost that matters for a coherent oracle, which runs the play, copies the root and runs the play backward. **Clean** means the root is held alone.

## How the numbers were found

`tree_clock.cpp` runs a breadth-first search over boards. It treats two boards that differ by swapping the two child subtrees of any node as the same, which carries legal moves to legal moves and fixes the start and both goals, so the distances are exact. Every move is its own inverse, so it only needs the last two layers in memory.

```sh
g++ -O3 -march=native -o tree_clock tree_clock.cpp
./tree_clock 5 8          # height 5, 8 slots
./tree_clock 3 6 clean    # also print one least clean play
```

A dash means the goal can't be reached in that room.

| Height | Slots | Reach | Clean | Boards visited |
|---:|---:|---:|---:|---:|
| 1 | 3 | 3 | 5 | 6 |
| 2 | 4 | 10 | – | 20 |
| 2 | 5 | 9 | 17 | 38 |
| 3 | 5 | 29 | – | 197 |
| 3 | 6 | 24 | 53 | 584 |
| 3 | 7 | 23 | 45 | 903 |
| 4 | 6 | 84 | – | 4,185 |
| 4 | 7 | 63 | 155 | 17,112 |
| 4 | 8 | 54 | 115 | 45,129 |
| 4 | 9 | 53 | 105 | 98,837 |
| 5 | 8 | 190 | 429 | 826,432 |
| 5 | 9 | 161 | 339 | 3,406,088 |
| 5 | 10 | 140 | 295 | 12,042,209 |
| 5 | 11 | 125 | 261 | 38,765,668 |
| 5 | 12 | 116 | 241 | 115,526,948 |
| 5 | 13 | 113 | 225 | 321,589,079 |
| 6 | 9 | 531 | – | 51,366,736 |
| 6 | 10 | 402 | 1,001 | 340,107,572 |

Each first row for a height is the least room in which reach is possible. It agrees with the reach stock h − 1 + d(h+1) from the paper. The first room with a clean entry agrees with the clean stock h + d(h).

## Two lower bounds, and where they are met

**Reach takes at least 2N − S moves in S slots.** Every node has to be placed at least once, because the root needs its children and so on down. At the moment the root first goes down at most S nodes are held, so at least N − S of them were lifted first.

**Clean takes at least 4N − 1 − 2S moves.** Look at the last time the root is placed. Before it, every other node was placed at least once and at most S − 1 of them are held, which takes at least 2N − 1 − S moves. Read the rest of the play backward and drop the root: it is a play on the two subtrees, in S − 1 slots, that ends holding both children, and it takes at least as many.

Both bounds are met exactly once there is enough room. Reach first meets its bound at 3, 4, 6, 8 and 13 slots for heights 1 to 5; clean at 3, 5, 7, 9 and 13. In that range one extra slot saves exactly one move on reach and two on clean. Below it, nodes have to be computed more than once, and the clock rises far above the bound: at height 5 with 12 slots reach takes 116 against a bound of 114.

Both bounds are checked in Coq for any tree in which a node needs its children, and for the complete binary tree in particular, in [`monograph/checks/ch22_tree_floors.v`](../../monograph/checks/ch22_tree_floors.v). The same file checks plays that meet them: 10 moves at height 2 with 4 slots, 5 at height 1 with 3, and 17 at height 2 with 5.

## At the least room

**Reach at h + 2 slots.** For heights 1 to 4, where h + 2 slots is the least room, reach takes exactly 3^h + h − 1 moves: 3, 10, 29, 84. From height 5 on, reach needs h + 3 slots.

**Reach splits into two parts at the least room.** Write C(h, S) for the clean clock and R(h, S, k) for the least moves to hold the root among at most k pennies. At the least reach room S for height h,

R(h, S) = C(h − 1, S) + R(h − 1, S − 1, S − 2) + 1.

That is: get the left child alone, then reach the right child in the remaining room while leaving one slot spare, then place the root. It holds for every height from 2 to 6. At height 6 it predicts the searched value from height-5 numbers alone: 339 + 191 + 1 = 531. If it holds at height 7, whose least reach room is 10, it predicts 1,001 + 532 + 1 = 1,534 moves, since holding the height-6 root among at most 8 pennies in 9 slots takes 532. That case is beyond the search. With more room it fails, because leftover pennies on the left can then be cleared while the right side works (height 3 at 6 slots takes 24, against 26 for the split).

**Clean is not reach followed by its reverse.** Reaching the root and then undoing everything else costs 2(ready + 1) − 1, where ready is the least moves to hold both children of the root in S − 1 slots. That matches the clean clock with spare room, but at tight room the best clean play is shorter: 53 against 55 at height 3 with 6 slots, 155 against 165 at height 4 with 7, and 429 against 479 at height 5 with 8. The best plays clear the subtrees in a different order on the way down than on the way up.

## Clean at least room

Write M(k, a, b, c) for the least moves on a height-k tree to go from empty to a board holding the root among at most c pennies in a slots, and from there back to empty in b slots.

**At least clean room S, for every height from 2 to 6,**

C(h, S) = C(h − 1, S) + C(h − 1, S − 1) + 1 + M(h − 1, S − 1, S − 2, S − 2).

For heights 2 to 6 this gives 5 + 5 + 1 + 6 = 17, 15 + 17 + 1 + 20 = 53, 45 + 53 + 1 + 56 = 155, 115 + 155 + 1 + 158 = 429 and 295 + 339 + 1 + 366 = 1,001, the searched values.

**Why, and what is still missing.** Count the switches a play makes between working in the left subtree and working in the right one. Among plays with at most two switches, the least clean cost is

B(h, S) = min over j of M(h − 1, S, S − 1, j) + M(h − 1, S − j, S − 1 − j, S − 1 − j) + 1.

The proof: in a play shaped left, right, left, the right subtree is empty before and after its block, so the root is placed inside that block while the left subtree holds some fixed board of j pennies. At least clean room every j ≥ 2 leaves the right subtree too little room to clear itself, so B reduces to the formula above. The formula is therefore exact as soon as some optimal clean play at least room switches at most twice. A search restricted to two switches confirms that at heights 3, 4 and 5, and at height 6 the formula agrees with the full search, but there is no proof for every height. With spare room it can fail: at height 4 with 8 and 9 slots the best plays switch four times (115 and 105, against 119 and 107).

**The same reduction for reach.** Except at heights 1, 5, 133 and the other heights where the least reach room jumps, the reach split above is exactly the best play with one switch. So it holds at every height as soon as some optimal reach play at least room switches once. Part of that is proved. Let R be the subtree cleared last. When R's play first needs all S − 1 slots, the other subtree holds one penny. If that penny is the other child itself, moving the other subtree's earlier work in front gives a play that is no longer and switches once. The case where the penny is some other node is open.

**The 3^h + h − 1 pattern** comes from two identities that hold up to height 3 and fail at height 4: C(k, k + 3) = 2·3^k − 1 and R(k, k + 2, k + 1) = 3^k + k. It ends exactly where h + 2 stops being the least reach room.

## Where the lower bounds take over

**Reach meets 2N − S exactly when some play places every node only once and never holds more than S.** Every play makes at least N placements, and its final board has at most S pennies, so it makes at least 2N − S moves, with equality only when nothing is placed twice and the final board is full. Conversely, from a play that places each node once, skip its latest lifts to fill the final board without raising its peak. So the bound holds from that least peak T(h) up to N slots. **Clean meets 4N − 1 − 2S exactly from room 1 + P(h − 1),** where P(k) is the least peak of such a play on two height-k trees that ends holding both roots: equality forces both halves around the last root placement to place every node once.

In such a play a lifted node's children stay held for its whole lifetime, and a node that is never lifted has its children held when it is placed. Merging the two subtrees' sequences of held counts in the order of Liu's hill–valley merge (J. W. H. Liu, "An application of generalized tree pebbling to sparse matrix factorization", SIAM J. Algebraic Discrete Methods 8, 1987) gives a recursion for the least peak. It reproduces the searched thresholds (reach 3, 4, 6, 8, 13; clean 3, 5, 7, 9, 13) and predicts reach 18 and 26 and clean 19 and 27 at heights 6 and 7. Plays meeting the bounds there are checked: reach takes 236 moves at height 6 with 18 slots and 484 at height 7 with 26, and clean 469 and 965 with 19 and 27. So the thresholds are at most those values. That they are not lower rests on the merge order being optimal for these sequences, which was checked against an exact computation on random cases but not proved.

[Tools and plays](tree_clock_tools/README.md)

## Against the known constructions

| Height | Clean stock | Chan–Lauria–Nordström–Vinyals | Planner without search | Exact |
|---:|---:|---:|---:|---:|
| 2 | 5 | 21 | 17 | 17 |
| 3 | 6 | 65 | 57 | 53 |
| 4 | 7 | 199 | 173 | 155 |
| 5 | 8 | 599 | 523 | 429 |
| 6 | 10 | 2,397 | 1,375 | 1,001 |

For reach at the least room the planner's divide-and-conquer gives 11, 29, 88, 230 and 689 at heights 2 to 6, against exact values of 10, 29, 84, 190 and 531. The construction counts are upper bounds; the exact column is optimal.

## What is still open

These are exact values for heights up to 6 and a decomposition checked on that range. None of it is a proof for every height. Three things would turn it into one:

1. A proof that some optimal clean play at least room switches between the subtrees at most twice, which makes the clean formula exact at every height. The two-segment values M still come from search one height down; a fully recursive form needs more segments.
2. The remaining case of the one-switch lemma, which makes the reach split exact at every height.
3. A proof that the hill–valley merge is optimal here, which fixes the thresholds.
4. The same with marks, which the paper treats separately.
