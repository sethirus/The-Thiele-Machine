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

**The same reduction for reach, now proved.** Except at heights 1, 5, 133 and the other heights where the least reach room jumps, the reach split above is exactly the best play with one switch. That some optimal reach play at least room switches only once is now proved at every such height where the least clean room is the same one height down, that is every height except 2, 6, 134 and the others just after a jump. At those it is proved given the inequality (I) below, which holds at heights 2 and 6 from the searched values. So the split is exact at every height from 2 to 133, and the prediction for height 7 is a theorem: reaching the root of a height-7 tree in its least room of 10 slots takes exactly 1,001 + 532 + 1 = 1,534 moves.

The proof uses three facts about an optimal play.

- *(F0) No closed walks.* If one subtree's moves go from empty back to empty, deleting them keeps the play legal and makes it shorter. So once a subtree starts it never empties again, and the root is never placed and lifted in a pair.
- *(SW) Swapping blocks.* Take two times s < p with no root move between them. If one subtree A never holds fewer pennies than it did at s, and the other subtree B never holds fewer than it will at p, then all of B's moves in between can be moved in front of all of A's. Every board stays within the room, and the boards at s and p are unchanged.
- *(\*) Reaching from one penny is no cheaper in room.* On a height-k tree, a play that starts from a single penny other than the root and reaches the root has a board of at least the least reach room. If the least clean room is the same one height down, look back from the root placement to the last time a child subtree was empty: that subtree then reaches its root while the other holds a penny. Otherwise clearing the single penny first would give a reach from empty in less than the least room, which the space theorem rules out. The search checks this exhaustively to height 4 from every single penny.

Now take an optimal reach play. Say the left subtree starts first. The right subtree has to reach its root from empty, so at some point it holds S − 1 pennies, and the left then holds exactly one. Swapping (SW) moves the left's earlier work in front. From there, whichever subtree holds a single penny either keeps it to the end, when it is its own root, or by (\*) the other side must later fill S − 1 slots while this side holds one penny, and (SW) applies again. Each swap moves forward in time, so the process ends with a play of the same length made of one-subtree blocks, every block after the first run while the other subtree holds a single penny. If the subtree frozen at its root is the left one, joining each subtree's blocks gives the split, so it is optimal. If it is the right one, the right subtree would have to clear itself in S − 1 slots. Where the least clean room is the same one height down, reading that play backward forces a reach in too little room, so this can't happen. Otherwise the play costs at least C(h − 1, S − 1) + R(h − 1, S, S − 2) + 1, which is no less than the split exactly when

(I)  C(h − 1, S − 1) + R(h − 1, S, S − 2) ≥ C(h − 1, S) + R(h − 1, S − 1, S − 2).

At height 2 this holds with equality, 5 + 4 = 5 + 4, and at height 6 as 429 + 119 or more against 339 + 191. The frozen penny really can be a node other than the child: at height 2 a third of sampled optimal plays end that way, so the exchange is needed. Running the whole procedure on thousands of random optimal plays at heights 2, 3 and 4 kept every step legal and every length unchanged.

**The clean formula, proved given one inequality.** Where the least clean room is the same one height down, an optimal clean play places the root once, so it is a play to some board W in S slots, the root, and the reverse of a play to W in S − 1 slots. The second play runs in one more than the least reach room, so the same swaps freeze one subtree at its child. Moving that subtree's later work into the first play gives a clean play that switches at most twice, unless the first play fills all S slots in one subtree before the other starts. That case is handled by the inequality

(M′)  d_{S−1}(W) − d_S(W) ≤ C(h − 1, S − 1) − C(h − 1, S) for every board W holding the root among at most S − 2 pennies, reachable in S − 2 slots,

where d_a(W) is the least moves from empty to W in a slots. The search finds the largest left side 0, 2 and 4 against right sides 2, 8 and 40 for heights 3, 4 and 5, so (M′) holds with room to spare there, but it is not proved in general. The obstacle is that before the root comes down two pennies can sit in the idle subtree, so the single-penny swap isn't available. The heights just after a jump, such as 6 and 134, are not covered by this argument; at height 6 the formula agrees with the full search.

**The clean formula through height 7, by a direct bound.** A second argument needs no swaps. In the second half of an optimal clean play, which runs in one more than the least reach room, look at the first time one subtree B fills the least reach room. The other subtree then holds one penny. If that penny isn't its root, the reach-from-one-penny fact (\*) makes it fill the least reach room later while B holds one penny, and so on. Times only increase, so some subtree passes through its root alone. Splitting both halves of the play at that point, and counting each piece against the clock of its room, gives

C(h, S) ≥ min(F, L_a, L_b, L_ab), where F is the formula's value,

L_a = 2C(h − 1, S − 1) + 1 + min over W of [d_S(W) + d_(S−2)(W)], L_b = C(h − 1, S) + C(h − 1, S − 2) + 1 + 2R(h − 1, S − 1) and L_ab = C(h − 1, S − 1) + C(h − 1, S − 2) + 1 + R(h − 1, S) + R(h − 1, S − 1),

with W over boards holding the root that are reachable in S − 2 slots. L_b and L_ab only arise just after a jump (heights 2, 6, 134, …); elsewhere C(h − 1, S − 2) is infinite. So the formula holds whenever L_a ≥ F, an inequality (N1) weaker than (M′), plus L_b ≥ F and L_ab ≥ F just after a jump. With the searched values these hold at every height from 2 to 6, so the formula is proved there by this route too, including height 6 (1,009, 1,047 and 1,070 against 1,001). At height 7 a further search of the 197,617 boards on a height-6 tree reachable in 9 slots gives M(6, 10, 9, 9) = 1,004, and crude bounds give L_a ≥ 1,011. So

C(7, 11) = C(6, 11) + 2,006,

proved, where C(6, 11) is at most 787 but not computed exactly. A general version of (M′), bounding the gap d_a(W) − d_(a+1)(W) of any board by the clock's gap, is false: at height 4 one board loses 92 moves going from 8 slots to 7, against 40 for the clock. So a proof at every height has to use that W is reachable in the least reach room.

**The 3^h + h − 1 pattern** comes from two identities that hold up to height 3 and fail at height 4: C(k, k + 3) = 2·3^k − 1 and R(k, k + 2, k + 1) = 3^k + k. It ends exactly where h + 2 stops being the least reach room.

## Where the lower bounds take over

**Reach meets 2N − S exactly when some play places every node only once and never holds more than S.** Every play makes at least N placements, and its final board has at most S pennies, so it makes at least 2N − S moves, with equality only when nothing is placed twice and the final board is full. Conversely, from a play that places each node once, skip its latest lifts to fill the final board without raising its peak. So the bound holds from that least peak T(h) up to N slots. **Clean meets 4N − 1 − 2S exactly from room 1 + P(h − 1),** where P(k) is the least peak of such a play on two height-k trees that ends holding both roots: equality forces both halves around the last root placement to place every node once.

In such a play a lifted node's children stay held for its whole lifetime, and a node that is never lifted has its children held when it is placed. Merging the two subtrees' sequences of held counts in the order of Liu's hill–valley merge (J. W. H. Liu, "An application of generalized tree pebbling to sparse matrix factorization", SIAM J. Algebraic Discrete Methods 8, 1987) gives a recursion for the least peak. It reproduces the searched thresholds (reach 3, 4, 6, 8, 13; clean 3, 5, 7, 9, 13) and predicts reach 18 and 26 and clean 19 and 27 at heights 6 and 7. Plays meeting the bounds there are checked: reach takes 236 moves at height 6 with 18 slots and 484 at height 7 with 26, and clean 469 and 965 with 19 and 27.

**The recursion is exact, so the thresholds are proved.** Three facts about any play that places each node once:

1. Every node below v is placed before v, and after v is placed its subtree only loses pennies.
2. Every lifted node has a nearest ancestor that is never lifted, and the lift comes after that ancestor is placed. Moving each such lift to just after that placement, from the top down, keeps the play legal and never raises the count at any time.
3. After that, the held counts of v's subtree are an interleaving of its two children's sequences, followed by one step for v itself. That is exactly the recursion.

Order sequences by x ≼ y when a monotone matching of their positions puts x at or below y everywhere. Then ≼ keeps maxima and endpoints, survives appending, and composes: interleavings of smaller sequences can be matched below interleavings of larger ones. The key lemma is that for two sequences cut into hills and valleys, Liu's merge is ≼ every interleaving of them. Moving each sequence straight from a hill to its valley only lowers the profile, and swapping two adjacent segments from different sequences so that the one with the larger drop goes first never raises it, with an explicit matching of seven positions. Sorting by drop gives Liu's order. Liu proved his merge optimal for one fixed set of nodes kept to the end. The choice of which nodes to keep is the extra step, handled by keeping every undominated sequence in the recursion. By induction every place-once play is matched from above by one the recursion keeps, and each of those is realized by a play. So the recursion gives the least peaks exactly:

| h | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|
| reach threshold | 3 | 4 | 6 | 8 | 13 | 18 | 26 | 36 | 52 |
| clean threshold | 3 | 5 | 7 | 9 | 13 | 19 | 27 | 37 | 53 |

Through height 5 these match the exhaustive search, and through height 6 an independent recomputation (`tree_clock_tools/thresholds/burst2.py`). The lemma is also checked against every interleaving of 1,200 random pairs (`l2check.py`).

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

These are exact values for heights up to 6, a reach split proved from height 2 to 133, a clean formula proved to height 7, and the thresholds where the lower bounds take over, proved at every height. Three things would finish it:

1. A proof of (N1) at every height, and of L_b, L_ab ≥ F at the heights just after a jump from 134 on, which make the clean formula exact at every height. It is proved to height 7. The two-segment values M still come from search one height down; a fully recursive form needs more segments.
2. A proof of (I) at heights 134, g(5) + 1 and the later heights just after a jump, which makes the reach split exact at every height. It is already proved from 2 to 133.
3. The same with marks. [Room, time and marks on trees](tree_marks/README.md) gives the exact trade-offs to height six, the exact one-mark clean for wide enough rooms, and block laws that hold on every computed row but are not proved in general.
