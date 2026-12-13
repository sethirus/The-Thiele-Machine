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

1. A recursion for the clean clock at tight room. The reach split above reduces the oracle cost to clean values and one constrained reach, so this is the missing piece.
2. A proof that the reach split is optimal at the least room for every height, not only up to 6.
3. The same with marks, which the paper treats separately.
