# Exact tree clocks

How many moves does the reversible pebble game need on a complete binary tree, for a given number of slots and no marks? The paper gives constructions and leaves the asymptotic minimum-room optimum open. This note records exact answers for small trees, the bounds they meet, and one decomposition that holds at the least room.

A tree of height h has N = 2^(h+1) − 1 nodes. A leaf can be placed or lifted at any time. Any other node can be toggled while both its children are held. A placement needs a free slot. **Reach** means the root is first held, with any other pennies still down; this is the cost that matters for a coherent oracle, which runs the play, copies the root and runs the play backward. **Clean** means the root is held alone.

## Four exact clocks at arbitrary stock and budget

[The second part of *Workings* and §25.14 of the specification](../../monograph/forest_clock.tex)
give one recurrence for all heights. Remove the root. The table remembers
the exact occupied squares in the two branches together. At a picture with
both child roots and a spare penny, place the root. For a visit, stop here.
Leaving the answer alone ties up its penny on the way home. Moving the
answer to a permanent record frees that penny immediately. Copying takes
one more tick than moving. A record costs one toll in addition to the
allowed marks for lifts.

Here is what changes on the same fifteen squares. Each entry is a minimum
number of ticks. An impossible finish has no play at any deadline.

| Pennies | Marks | Visit | Root alone | Move and clear | Copy and clear |
|---:|---:|---:|---:|---:|---:|
| 5 | 0 | 29 | impossible | 58 | 59 |
| 5 | 1 | 25 | 41 | 42 | 43 |
| 6 | 0 | 24 | 53 | 48 | 49 |

Run from the repository root.

```sh
python research/uncomputation/decomposition/graphs/check_forest.py
python -m pytest -q tests/test_forest_clock.py
python -c 'from research.uncomputation.decomposition.graphs.forest_clock import clocks; print(clocks(3,5,1))'
```

[Forest](decomposition/graphs/Forest.v) proves the two directions of the
path recurrence. [Forks](decomposition/graphs/Forks.v) constructs the
finite trees and proves that a penny per node always suffices.
[Four](decomposition/graphs/Four.v) computes the least time or proves
impossibility, then finds the least feasible stock and its optimum.
The [Python witness generator](decomposition/graphs/forest_clock.py)
searches just the outward and return distances needed. The tests compare
it to a separate search that keeps the root, permits repeated visits and
can delay recording. The table size grows exponentially in the number
of squares with unrestricted stock. The minimum-room growth rate and
compact certificates for large numerical instances remain separate questions.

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

## When equal loads hide a difference

Consider height two in four slots. Number the root 0, its children 1 and 2 and the two pairs of leaves 3, 4 and 5, 6. Both of the following plays end full after the fewest possible moves. The counts along each are 0, 1, 2, 3, 4. Neither holds the root.

| First four placements | Board | A shortest continuation to 0 |
|---|---|---|
| 3, 4, 1, 6 | {1, 3, 4, 6} | −3, −4, +5, +2, −5, +0 |
| 3, 4, 5, 6 | {3, 4, 5, 6} | −5, +1, −3, −4, +5, +2, −5, +0 |

In the first case we still need to place 5, 2 and 0. Since the board is full each placement needs a lift somewhere in the continuation. Six moves suffice. In the second case we still need 1, 2 and 0. The first move must lift a leaf, and its parent has yet to be placed. So we must put the leaf back too. Four placements and at least four lifts are necessary. The two rows exhibit equality.

This is why the load test is safe for scheduling walks **already chosen** on independent branches but cannot replace their finish boards when choosing the next operation. In particular neither child swaps nor their compositions can identify these two boards.

## Two lower bounds, and where they are met

**Reach takes at least 2N − S moves in S slots.** Every node has to be placed at least once, because the root needs its children and so on down. At the moment the root first goes down at most S nodes are held, so at least N − S of them were lifted first.

**Clean takes at least 4N − 1 − 2S moves.** Look at the last time the root is placed. Before it, every other node was placed at least once and at most S − 1 of them are held, which takes at least 2N − 1 − S moves. Read the rest of the play backward and drop the root: it is a play on the two subtrees, in S − 1 slots, that ends holding both children, and it takes at least as many.

Both bounds are met exactly once there is enough room. Reach first meets its bound at 3, 4, 6, 8 and 13 slots for heights 1 to 5; clean at 3, 5, 7, 9 and 13. In that range one extra slot saves exactly one move on reach and two on clean. Below it, nodes have to be computed more than once, and the clock rises far above the bound: at height 5 with 12 slots reach takes 116 against a bound of 114.

Both bounds are checked in Coq for any tree in which a node needs its children, and for the complete binary tree in particular, in [`monograph/checks/ch22_tree_floors.v`](../../monograph/checks/ch22_tree_floors.v). The same file checks plays that meet them: 10 moves at height 2 with 4 slots, 5 at height 1 with 3, and 17 at height 2 with 5.

## At the least room

**Reach at h + 2 slots.** For heights 1 to 4, where h + 2 slots is the least room, reach takes exactly 3^h + h − 1 moves: 3, 10, 29, 84. From height 5 through height 132, reach needs h + 3 slots.

**Reach splits into two parts at the least room.** Write C(h, S) for the clean clock and R(h, S, k) for the least moves to hold the root among at most k pennies. At the least reach room S for every height h ≥ 2,

R(h, S) = C(h − 1, S) + R(h − 1, S − 1, S − 2) + 1.

That is: get the left child alone, then reach the right child in the remaining room while leaving one slot spare, then place the root. It holds for every height from 2 to 6. At height 6 it predicts the searched value from height-5 numbers alone: 339 + 191 + 1 = 531. At height 7 the least reach room is 10 and the split gives 1,001 + 532 + 1 = 1,534 moves, since holding the height-6 root among at most 8 pennies in 9 slots takes 532. The [last full branch](tree_clock_tools/checked/Seven.v) proves this minimum even with arbitrary switches, and [Room7](tree_clock_tools/checked/Room7.v) excludes nine places. With more room it fails, because leftover pennies on the left can then be cleared while the right side works (height 3 at 6 slots takes 24, against 26 for the split).

**Clean is not reach followed by its reverse.** Reaching the root and then undoing everything else costs 2(ready + 1) − 1, where ready is the least moves to hold both children of the root in S − 1 slots. That matches the clean clock with spare room, but at tight room the best clean play is shorter: 53 against 55 at height 3 with 6 slots, 155 against 165 at height 4 with 7, and 429 against 479 at height 5 with 8. The best plays clear the subtrees in a different order on the way down than on the way up.

## Clean at least room

Write M(k, a, b, c) for the least moves on a height-k tree to go from empty to a board holding the root among at most c pennies in a slots, and from there back to empty in b slots.

**At least clean room S, for every height from 2 to 7,**

C(h, S) = C(h − 1, S) + C(h − 1, S − 1) + 1 + M(h − 1, S − 1, S − 2, S − 2).

For heights 2 to 6 this gives 5 + 5 + 1 + 6 = 17, 15 + 17 + 1 + 20 = 53, 45 + 53 + 1 + 56 = 155, 115 + 155 + 1 + 158 = 429 and 295 + 339 + 1 + 366 = 1,001, the searched values.

**Why, and what is still missing.** Count the switches a play makes between working in the left subtree and working in the right one. Among plays with at most two switches, the least clean cost is

B(h, S) = min over j of M(h − 1, S, S − 1, j) + M(h − 1, S − j, S − 1 − j, S − 1 − j) + 1.

The proof: in a play shaped left, right, left, the right subtree is empty before and after its block, so the root is placed inside that block while the left subtree holds some fixed board of j pennies. At least clean room every j ≥ 2 leaves the right subtree too little room to clear itself, so B reduces to the formula above. The formula is therefore exact as soon as some optimal clean play at least room switches at most twice. A search restricted to two switches confirms that at heights 3, 4 and 5, and at height 6 the formula agrees with the full search, but there is no proof for every height. With spare room it can fail: at height 4 with 8 and 9 slots the best plays switch four times (115 and 105, against 119 and 107).

**Which heights does the argument cover?** [Across.across](tree_clock_tools/checked/Across.v) gives the split at stock h + 3 for every h ≥ 7, at every deadline. That stock is the minimum through 132 by T21. [The smaller searches](../../tests/test_tree_exchange.py) handle heights 2 to 6. In particular height five jumps from six places to eight. The split costs 115 + 74 + 1 = 190, which equals the unrestricted minimum. The right child can be visited in 63 moves in seven places, but finishing with at most six occupied takes 74.

At height 133 the two minima are 137 and 135. A full child can leave two pennies on the other branch. The ordinary proof stops here. [The exchange below](#exchanging-two-clean-jobs) resolves this case and every later jump.

Run `python3 research/uncomputation/tree_clock_tools/checked/check_across.py`. The starting certificate excludes any visit at height five with seven places. Four columns of arrival times below the last join suffice to propose a graph. Coq checks that it covers every legal transition and contains no card with the root. With three columns the graph admits spurious root cards. [Exchange.factor](tree_clock_tools/checked/Exchange.v) lifts the obstruction to the two grandchildren at each fork. It derives both child optima from a successful visit and conversely assembles a legal play on the numbered tree. It requires neither a preselected shortest play nor advance knowledge of either optimum.

[Exchange.from_slots](tree_clock_tools/checked/Exchange.v) also proves the conditional step from (GD). Project a walk ending with one penny onto the subtree below that penny. Its projection is a clean walk and can be replaced by any clean walk on that subtree. If the second branch manages to finish clean in the smaller stock, its extra time pays to rebuild the lone penny in that stock. The proof carries this replacement forward through arbitrary moves, restarting the count when either branch empties. The argument can handle the jump itself with a different instance of (GD).

### A visit that cannot leave a spare

Let the parent need s + 2 and let a child finish clean in s + 1. Suppose every proper subtree of a child can finish clean in s. If a child could visit in s and finish with fewer than s, clean its sibling in s + 1, keep that root, use the proposed visit, and put down the parent. This contradicts the minimum. The obstruction also applies from any lone nonroot penny, since we could prepare it with s.

At some point one branch occupies s + 1. Otherwise both must finish with at least s, exceeding s + 1 in total for s > 1. A branch using s + 2 must also pass back through s + 1. At the last s + 1, the opposite branch has at most one penny. If it is its root, freeze that answer. Otherwise the opposite branch must finish with at least s, leaving the first branch with its root alone. Thus one branch really does pay a clean price. We need the comparison only if it was the second branch to start.

[Exchange.jump](tree_clock_tools/checked/Exchange.v) checks this reduction on actual numbered plays. Its invariant retains a weaker promise than inability to reach. With s places a branch can only reach by using at least s at the end. At parent placement the other branch must then be clean. A clean second branch requires s + 1 places at some earlier moment, when the first has one penny. The replacement described above now suffices. For height 133 use s = 135. The required comparison is

    C(j,136) − C(j,137) ≤ C(132,136) − C(132,137)    for 0 ≤ j < 132.

For height five put s = 6. The corresponding difference at height four is 155 − 115 = 40. The largest smaller difference is 45 − 43 = 2. Comparing six to seven would instead give 53 − 45 = 8, the wrong pair of stocks. The [separate search](../../tests/test_tree_exchange.py) checks those comparisons and the true optimum. That calculation alone gives no estimate at 132.

### Exchanging two clean jobs

[Division.minimum_visit](tree_clock_tools/checked/Divide.v) proves the split for **every height h ≥ 2** at minimum visit stock S, including 133, the next jump and all their successors. It needs no formula for the heights of the jumps. Give it any minimum in the numbered game. For every deadline the split fits if and only if some visit fits. This is an existence theorem about an optimum. Either branch can be first. A play with extra stock need not follow the rule (24 against 26 at height three with six places).

The new comparison is easiest to see at 133. Give a height-132 clean walk 136 places and a smaller clean walk 137. We can exchange the loans without increasing their combined time. The **137 stays fixed** as the proof descends through the big tree. Replacing both stocks by their predecessors would lose the desired inequality.

**One descent.** For a large clean job of height l in a places and a smaller one of height j < l in U > a, assume that a height-(l−2) visit cannot fit in a−4. Cut at the last placement of the large root. Ignore earlier pairs of root toggles. Read the return trip backwards in a−1 places. By the last-filling argument, one child X passes through its root alone. The other child Y uses at most a−2 throughout this reversed trip. Indeed the second branch cannot reach its root alone in a−2, since reversing such a clean walk up to the root toggle would require both grandchildren in a−3. Empty excursions can always be removed. [Routes.cut_board](tree_clock_tools/checked/Meeting.v) works on arbitrary walks and keeps both child boards.

Cut the reversed X path at that singleton. Its first piece is clean in a−1. Join the forward X path to the reversal of the other piece. This gives another clean X walk in a. Two Y paths reach an identical board in a and a−2. The paths cost at most the original time less one. Exchange the a−1 walk with the little job by induction. For equal heights just exchange the two plays. Now run X clean in U, run Y out in U−1, place the parent, undo Y in U−2 and clean away X in U−1. The smaller job fits in a−1 and therefore in a. [Trade.rise](tree_clock_tools/checked/Savings.v) proves this for any lengths, without assuming an optimal order of the original moves.

**Finding the obstruction.** At 133 the height-five exclusion propagates as far as needed. For the general case put k = h−1 and S−1 = k+d+2. A smaller tree that fits bodily in S−1 already has the same play in either stock. Otherwise set b = j−1. A visit in b+d would give height j clean in j+d+1. For every m ≤ 2^(b+d) it would also give a visit to height j+m in j+m+d+1. Prepare the left sibling roots down the right edge, then the clean foot at j. At each height i the sibling gets i+d+2 places by construction. A visit at i−1 gives that clean sibling by the parent construction. The given visit covers the base and strong induction covers all later calls. The m+1 held answers leave b+d+1 free. [Stair.climb](tree_clock_tools/checked/Ladder.v) crosses m links by preparing a midpoint, keeping it while climbing the rest and undoing its preparation under the final answer.

For d ≥ 2, h−j ≤ 2^(b+d) follows from 2^(j+1)−1 > S−1. At d = 0 we have h ≤ 4 and at most two links. At d = 1 through height six we have at most four. In both small cases j ≥ 2. For h ≥ 7 and d = 1 use [Across](tree_clock_tools/checked/Across.v) directly. Thus in every case needing exchange the proposed visit at b would reach h in S−1, a contradiction. The obstruction at b propagates to l−2 in a−4 at every descent with a = l+d+2.

**Returning to visits.** If a grandchild cannot be visited in S−3 use the ordinary last-filling proof. Otherwise the parent construction gives a clean child in S−1, and descent gives all proper subtrees clean in S−2. Apply the spare argument above. The exchange pays for rebuilding the first branch's lone penny if the second branch was the one to earn a clean finish. This proves the lower bound. Concatenating the two child jobs and placing the root gives the reverse implication. The exact clean clock for arbitrary heights remains a different question.

Run `python research/uncomputation/tree_clock_tools/checked/check_across.py` for a source-only replay including the height-five obstruction, assumption checks and coqchk.

### Earlier sufficient conditions

The proof uses three facts about an optimal play.

- *(F0) No closed walks.* If one subtree's moves go from empty back to empty, deleting them keeps the play legal and makes it shorter. So once a subtree starts it never empties again, and the root is never placed and lifted in a pair.
- *(SW) Swapping blocks.* Take two times s < p with no root move between them. If one subtree A never holds fewer pennies than it did at s, and the other subtree B never holds fewer than it will at p, then all of B's moves in between can be moved in front of all of A's. Every board stays within the room, and the boards at s and p are unchanged.
- *(\*) Reaching from one penny is no cheaper in room.* On a height-k tree, a play that starts from a single penny q other than the root and reaches the root has a board of at least ρ(k) pennies, the least reach room. This holds for every such q, the child of the root or any node below it. Write γ(k) for the least clean room. By the space theorem, ρ(k) − ρ(k − 1) is 1 or 2 and γ(k) = ρ(k − 1) + 2. If ρ(k) = ρ(k − 1) + 1, look back from the first root placement to the last time u at which a child subtree of the root was empty; there is one, since q lies in one child subtree and the other starts empty. If both were empty at u, the play reaches the root from an empty board and needs ρ(k). Otherwise the subtree that was empty at u has to reach its own root before the root is placed, while the other subtree is never empty, so some board holds ρ(k − 1) + 1 = ρ(k). If ρ(k) = ρ(k − 1) + 2, put a least clean play of the subtree under q in front. It needs at most γ(k − 1) ≤ ρ(k − 1) + 1 = ρ(k) − 1 slots, and together they reach the root from empty, so the play from q needs ρ(k). The search confirms the least room ρ(k) from every depth of q to height 5, and that at height 6 no lone penny reaches the root in 8 slots (`tree_clock_tools/proofs/lonepenny.cpp`).

Now take an optimal reach play. Say the left subtree starts first. The right subtree has to reach its root from empty, so at some point it holds S − 1 pennies, and the left then holds exactly one. Swapping (SW) moves the left's earlier work in front. From there, whichever subtree holds a single penny either keeps it to the end, when it is its own root, or by (\*) the other side must later fill S − 1 slots while this side holds one penny, and (SW) applies again. Each swap moves forward in time, so the process ends with a play of the same length made of one-subtree blocks, every block after the first run while the other subtree holds a single penny. If the subtree frozen at its root is the left one, joining each subtree's blocks gives the split, so it is optimal. If it is the right one, the right subtree would have to clear itself in S − 1 slots. Where the least clean room is the same one height down, reading that play backward forces a reach in too little room, so this can't happen. Otherwise the play costs at least C(h − 1, S − 1) + R(h − 1, S, S − 2) + 1, which is no less than the split exactly when

(I)  C(h − 1, S − 1) + R(h − 1, S, S − 2) ≥ C(h − 1, S) + R(h − 1, S − 1, S − 2).

At height 2 this holds with equality, 5 + 4 = 5 + 4, and at height 6 as 429 + 119 or more against 339 + 191. The frozen penny really can be a node other than the child: at height 2 a third of sampled optimal plays end that way, so the exchange is needed. Running the whole procedure on thousands of random optimal plays at heights 2, 3 and 4 kept every step legal and every length unchanged.

**A direct proof of the split, with (I) traded for an inequality on clean clocks.** The same facts give the split without moving any blocks. Take a height h with ρ(h) = ρ(h − 1) + 1, write k = h − 1 and S = ρ(h), so S − 1 = ρ(k), and take an optimal reach play. Call the subtree that starts first the left one. By (F0) neither subtree empties once started.

- The right subtree has to fill S − 1 slots to reach its root from empty, and the left then holds exactly one penny. Whenever one subtree fills S − 1 slots while the other holds a lone penny that isn't its own root, the other has to reach its root later, so by (\*) it fills S − 1 slots itself while the first holds exactly one penny. Times increase, so at some moment one subtree W holds its own root alone while the other fills S − 1. Deleting W's later moves keeps the play legal and makes it no longer, so we may take W frozen from then on.
- If W is the left subtree, its moves are a clean play in S slots. Every move of the right subtree is made while the left holds a penny, so the right's moves are a play in S − 1 slots that ends holding its root among at most S − 2 pennies. The play costs at least C(k, S) + R(k, S − 1, S − 2) + 1, the split.
- If W is the right subtree, its moves are a clean play in S − 1 = ρ(k) slots, which is impossible unless γ(k) = ρ(k), that is, unless k is one of the heights 1, 5, 133, … where the least reach room jumps. In that case let q be the left's lone penny at the first step, at some height j < k (it isn't the left child, or the left would have been frozen). Before that moment the left went from empty to {q} in at most S slots, at least C(j, S) moves. After it the right is never empty, so the left went on from {q} to its final board in S − 1 slots. Building q in S − 1 slots instead would cost C(j, S − 1) and give a reach in S − 1 slots ending with at most S − 2 pennies. So the play costs at least C(k, S − 1) + R(k, S − 1, S − 2) + 1 − [C(j, S − 1) − C(j, S)], and that is no less than the split as soon as

(GD)  C(j, γ(k)) − C(j, γ(k) + 1) ≤ C(k, γ(k)) − C(k, γ(k) + 1) for every j < k.

So at the heights just after a jump, (I) can be replaced by (GD) one height down: one more slot saves no more on a smaller tree than it saves on the height-k tree at its least clean room. (GD) involves clean clocks only. At k = 1 both sides are 0. At k = 5 the right side is 429 − 339 = 90 and the left sides are 10, 2, 0, 0 and 0 for j = 4, 3, 2, 1 and 0, from the table and the clean lower bound. Two cases reduce further. For j = k − 1 it follows wherever the clean formula holds at height k: the same two-switch play with one more slot is a construction for C(k, γ(k) + 1), and comparing it term by term with the formula leaves C(k − 1, γ(k)) − C(k − 1, γ(k) + 1) plus differences that are not negative. And for every j whose clean threshold is at most γ(k), (GD) holds at every height k ≥ 2: there the left side is 2 or 0 (the clean clock is 4N − 1 − 2S or 2N − 1), while the right side is at least 2, because an optimal clean play in fewer than N slots places some node twice, and keeping that node down from a lift to its next placement saves two moves for one more slot.

**The clean formula, proved given one inequality.** Where the least clean room is the same one height down, an optimal clean play places the root once, so it is a play to some board W in S slots, the root, and the reverse of a play to W in S − 1 slots. The second play runs in one more than the least reach room, so the same swaps freeze one subtree at its child. Moving that subtree's later work into the first play gives a clean play that switches at most twice, unless the first play fills all S slots in one subtree before the other starts. That case is handled by the inequality

(M′)  d_{S−1}(W) − d_S(W) ≤ C(h − 1, S − 1) − C(h − 1, S) for every board W holding the root among at most S − 2 pennies, reachable in S − 2 slots,

where d_a(W) is the least moves from empty to W in a slots. The search finds the largest left side 0, 2 and 4 against right sides 2, 8 and 40 for heights 3, 4 and 5, so (M′) holds with room to spare there, but it is not proved in general. The obstacle is that before the root comes down two pennies can sit in the idle subtree, so the single-penny swap isn't available. The heights just after a jump, such as 6 and 134, are not covered by this argument; at height 6 the formula agrees with the full search.

**The clean formula through height 7, by a direct bound.** A second argument needs no swaps. In the second half of an optimal clean play, which runs in one more than the least reach room, look at the first time one subtree B fills the least reach room. The other subtree then holds one penny. If that penny isn't its root, the reach-from-one-penny fact (\*) makes it fill the least reach room later while B holds one penny, and so on. Times only increase, so some subtree passes through its root alone. Splitting both halves of the play at that point, and counting each piece against the clock of its room, gives

C(h, S) ≥ min(F, L_a, L_b, L_ab), where F is the formula's value,

L_a = 2C(h − 1, S − 1) + 1 + min over W of [d_S(W) + d_(S−2)(W)], L_b = C(h − 1, S) + C(h − 1, S − 2) + 1 + 2R(h − 1, S − 1) and L_ab = C(h − 1, S − 1) + C(h − 1, S − 2) + 1 + R(h − 1, S) + R(h − 1, S − 1),

with W over boards holding the root that are reachable in S − 2 slots. L_b and L_ab only arise just after a jump (heights 2, 6, 134, …); elsewhere C(h − 1, S − 2) is infinite. So the formula holds whenever L_a ≥ F, an inequality (N1) weaker than (M′), plus L_b ≥ F and L_ab ≥ F just after a jump. With the searched values these hold at every height from 2 to 6, so the formula is proved there by this route too, including height 6 (1,041, 1,047 and 1,070 against 1,001; L_a = 2·339 + 1 + M(5, 10, 8, 8) with M(5, 10, 8, 8) = 362). At height seven the second alternative already gives 2,800 moves.

#### Why the two paths must meet

Cut at the last placement of the height-seven root. Read the return trip backwards. Now two paths in rooms eleven and ten arrive at exactly the same two height-six boards. Each must have its own root. The cost of one path cannot be minimized by choosing an endpoint that the other path misses.

Here is the lower bound in [Routes.cut](tree_clock_tools/checked/Meeting.v). Forget a child's work each time it empties. Of the two surviving paths on the return side, the first child has room ten and the second has at most nine. In the first child the path must have passed through its own root alone. To see why, take the last time either child holds at least nine. The other then has at most one. An empty board or a lone nonroot cannot reach its root in eight (the height-five obstruction in [Exchange.wait_case](tree_clock_tools/checked/Exchange.v)). If neither ever held nine the same obstruction applies. The second child cannot have reached its root alone in nine. So the first child pays at least 1,001 on this side. Move its remaining segment, reversed, onto the other path. This gives a clean finish on that path too.

* With eleven places for this finish it costs at least 783. The other child must reach one and the same board in ten and nine. Its two paths cost at least 1,004 together, as proved below.
* With ten places the clean finish costs another 1,001. The other visits cost at least 531 and 266. The latter already follows from the height-five visits in eleven and ten, 125 + 140 + 1.

Including the parent, the lower bound is 1 + min(1,001 + 783 + 1,004, 2·1,001 + 531 + 266) = 2,789. [CleanSeven](tree_clock_tools/checked/CleanSeven.v) gives all the moves. Its meeting paths take 531 and 473 and agree at every one of the 127 sites. Undoing the return path leaves just the top.

**Where the 1,004 comes from.** On the nine-place path stop just as its root first goes down. Transfer all subsequent child moves in reverse order to the ten-place path, ignoring root toggles. Charge at least one root placement on each path. The two child boards now share at most eight places, so neither holds more than seven. Apply the same last-large-child argument one level down. A lone nonroot is no help in seven places since every smaller tree can be built cleanly there and a height-five visit is impossible there. This time the second child *can* have been alone. The three lower bounds before the two placements are

* 339 + 295 + 368 = 1,002 if the clean child gets ten on the other path,
* 2·339 + 190 + 140 = 1,008 if it gets nine,
* 429 + 295 + 2·140 = 1,004 if the second child was alone in eight.

The 368 is a joint lower bound in rooms nine and eight. [Shared](tree_clock_tools/checked/Shared.v) follows the first walk up to a card and the second backwards from **that card**. No uniqueness of a board's representation is assumed. The first label starts at zero and increases by at most one along an edge. The second ends at zero and decreases by at most one along an eight-place edge. At every card with its root and fewer than eight pennies the labels sum to at least 368. Dropping the last restriction gives only 366 on this graph. The check covers 16,187 cards built from 730,814 ordered positions.

Run [check_meeting.py](tree_clock_tools/checked/check_meeting.py) to regenerate the labels, kernel-check the inequalities and run the 2,789-move witness. [Combined.reduced](tree_clock_tools/checked/Combined.v) takes the earlier bounds as explicit premises. The separate replays supplying them are TREE-ACROSS (Across.exclude at five), TREE-PHOTO (Small.time5_8, Nine.time5_9, Finish10.time5_10 and Finish11.time5_11), TREE-NINE (Six.time6_9), TREE-TEN (Short10.time6_10) and TREE-ELEVEN (Time11.clean11).

The height-six calculation with 11 slots gives 783. In 12 slots it gives C(6, 12) = 723. A general version of (M′), bounding the gap d_a(W) − d_(a+1)(W) of any board by the clock's gap, is false: at height 4 one board loses 92 moves going from 8 slots to 7, against 40 for the clock. So a proof at every height has to use that W is reachable in the least reach room.

**Which clean plays the formula is proved against.** The direct bound can be sharpened so that what is left concerns only boards of one or two pennies, at every height. Take h ≥ 3, write k = h − 1 and ρ = ρ(k), so the least clean room is S = γ(h) = ρ + 2, and γ(k) is ρ + 1, or ρ when k is a height where the reach room jumps (5, 133, …, so h = 6, 134, …). Write F for the formula's value, M₁ = M(k, ρ + 1, ρ, ρ), and d_a(Z) for the least moves from empty to a board Z of one subtree in a slots.

1. An optimal clean play places the root once: a placement that isn't the last is followed by a lift before the next placement, and deleting the pair only frees room. So the play is a part Π₁ that reaches a board (A, B) holding both children in S slots without touching the root, the root placement, and a part Π₂ that clears both subtrees with at most ρ + 1 pennies in them. By (F0), within Π₁ and within Π₂ no subtree empties and starts again.
2. Read Π₂ backward. It fills both subtrees from empty in ρ + 1 slots, ending with both children held. At the first moment one subtree holds ρ pennies the other holds at most one; if it holds none, it still has to fill ρ slots later, when the first holds exactly one. From there the argument of the direct reach proof, with (\*), gives a moment at which one subtree X holds its root alone and the other, Y, holds ρ pennies.
3. After that moment X has to clear its root alone, which takes γ(k) slots. If γ(k) = ρ + 1, Y is empty by then and stays empty, so all of Y's moves in Π₂ are made while X holds a penny: Y clears B in ρ slots, at least d_ρ(B) moves, and X clears in ρ + 1 slots, at least C(k, ρ + 1). If γ(k) = ρ, X needs ρ pennies at some later moment, when Y holds at most one; if Y is empty at one such moment, the same holds. Otherwise Y holds exactly one penny at each such moment; call y its penny at the first. Then X never holds more than ρ while it clears, at least C(k, ρ) moves, and Y clears B down to {y} in ρ slots and then {y} in at most ρ + 1, at least d_ρ(B) − [C(j, ρ) − C(j, ρ + 1)] moves, where j is the height of y. The two changes together are at least C(k, γ(k)) − C(k, γ(k) + 1) − [C(j, γ(k)) − C(j, γ(k) + 1)], which is not negative by (GD), or zero when y is Y's own root.
4. X goes from empty to its root alone, through A, in at most S slots: at least C(k, ρ + 2) moves before it clears.
5. If Y never holds all S pennies during Π₁, it builds B in ρ + 1 slots, and the play costs at least C(k, ρ + 2) + C(k, ρ + 1) + 1 + d_(ρ+1)(B) + d_ρ(B) ≥ F.

So an optimal clean play at least room costs at least F unless it is *exceptional*: the subtree that starts first fills all S slots before the other starts, and it is also the first to empty after the root is placed. The formula can fail at h only if every optimal play is exceptional. This needs (GD) at the heights just after a jump and nothing at the others. A play with at most two switches is never exceptional, so this replaces "among plays that switch at most twice" by a much larger class. For the exceptional plays:

6. X starts after Y has filled S slots and Y is never empty afterwards, so X never holds more than ρ + 1 before it clears, and costs at least 2C(k, ρ + 1). X has to fill ρ slots to reach its root, and at that moment Y holds a board Z of one or two pennies. Before it, Y built Z in S slots; after it, Y never holds more than ρ + 1, going from Z to B and back to empty. So Y costs at least d_S(Z) + d_(ρ+1)(Z), and also at least d_S(Z) + d_(ρ+1)(B) − d_(ρ+1)(Z) + d_ρ(B) ≥ d_S(Z) − d_(ρ+1)(Z) + M₁. Just after a jump, in the second case of step 3, this second bound loses C(j, ρ) − C(j, ρ + 1) and X gains C(k, ρ) − C(k, ρ + 1), as there.

Comparing with F, the clean formula holds at height h as soon as

(N2) every board Z on the height-k tree with one or two pennies has d_a(Z) − d_(a+1)(Z) ≤ C(k, a) − C(k, a + 1), or d_a(Z) + d_(a+1)(Z) ≥ M₁ − [C(k, a) − C(k, a + 1)], where a = ρ(k) + 1,

together with (GD) at k when k is a height where the reach room jumps. This takes the place of (N1), and of L_b, L_ab ≥ F just after a jump.

Where the reach room doesn't jump at k, a = γ(k) and the single pennies below the root are exactly (GD) above. Unlike (M′) and (N1), which range over every board reachable in ρ slots, (N2) is one inequality for each board of at most two pennies, one height down; M₁ is the same number that appears in F. The search confirms it at k = 2, 3, 4 and 5, each time with the first alternative: the largest gaps over boards without the root are 0, 4, 10 and 12 against 2, 8, 40 and 44, and boards holding the root reach the bound exactly, as the root alone must (`proofs/n2check.cpp`). With (GD) at k = 5 this reproves heights 3 to 6, the case just after a jump included, using one-height-down values on at most 56 small boards in place of L_a, L_b and L_ab. The exceptional plays are not close to optimal there: the least exceptional plays take 61, 161 and 467 moves against 53, 155 and 429 (`proofs/exceptional.cpp`), and the bound of step 6 alone gives 55, 161 and 465 (`proofs/exbound.cpp`). The first alternative alone is not a general law: at k = 5 in γ(5) = 8 slots, a room (N2) doesn't use, the board of the root and RRR has gap 92 against 90.

**(N1) is enough, also just after a jump.** Step 6 can bound Y without Z. Y builds its board B at the root placement in S slots. Where the reach room doesn't jump at k, and in the first case of step 3 where it does, Y then clears B while the root and X are held, so in ρ slots. So Y costs at least M₂ = M(k, ρ + 2, ρ, ρ), and an exceptional play costs at least 2C(k, ρ + 1) + 1 + M₂, which is L_a. In the second case of step 3, just after a jump, Y loses C(j, ρ) − C(j, ρ + 1) and X gains C(k, ρ) − C(k, ρ + 1), as before. So the formula at h follows from (N1) at k = h − 1 where the reach room doesn't jump at k, and from (N1) with (GD) at k where it does. L_b and L_ab are not needed. (N1) is one inequality per height:

M(k, ρ + 1, ρ, ρ) − M(k, ρ + 2, ρ, ρ) ≤ C(k, ρ + 1) − C(k, ρ + 2).

At k = 2, 3, 4 and 5 the left side is 20 − 20, 56 − 54, 158 − 154 and 366 − 362, that is 0, 2, 4 and 4, against 2, 8, 40 and 44 on the right (`midtab`).


**Boards of one or two pennies, at every height.** Most of (N2) can be written in clean clocks. Write Δ(h, S) = C(h, S) − C(h, S + 1) for what one more slot saves on a height-h tree, and G(h) = Δ(h, γ(h)). Write U(h, s) = C(h − 1, s) + C(h − 1, s − 1) + 1 + M(h − 1, s − 1, s − 2, s − 2) for the two-switch construction, and D(h, s) = U(h, s) − C(h, s) ≥ 0 for how far it is from optimal. In every room S:

- *One penny.* If x has height i, then d_S({x}) = C(i, S), since moves outside the subtree of x can be deleted.
- *Two separate pennies.* If x and y, of heights i and i′, lie in disjoint subtrees, then d_S({x, y}) = min(C(i, S) + C(i′, S − 1), C(i′, S) + C(i, S − 1)). Building one and then the other gives this. For the lower bound, look at the last time one of the two subtrees, say y's, is empty. From then on x's subtree holds a penny, so y's later moves are a clean play in S − 1 slots, and x's moves are a clean play in S slots.
- *A leaf below a penny.* If y is a leaf below x, then d_S({x, y}) = C(i, S) − 1. The last move of a clean play lifts a leaf, because the board before it holds the root and one other penny, and that penny has to be liftable on its own. Every leaf below x is alike under the swaps.
- *Two nested pennies.* If y lies below x, with heights i′ < i, then

  C(i, S) − C(i′, S − 1) ≤ d_S({x, y}) ≤ C(i, S) − C(i′, S − 1) + D(i, S) + Σ D(h, S − 1),

  with the sum over the heights i′ < h < i of the nodes strictly between x and y. The lower bound comes from clearing y with x held. For the upper bound, run the two-switch play at x with y's side built first, and in its last phase clear that side down to {y} instead of to nothing. Getting from {y} up to each node w on the path costs, at each step, the two-switch play at w started with its child on the path already built: U − C one height down.

The search confirms the first three forms in every room at heights 2, 3 and 4, and in rooms 8 to 11 at height 5. The nested lower bound is exact for most nested boards (`proofs/pairs.cpp`).

Where the clean formula holds at h, D(h, γ(h)) = 0. Comparing the construction one room up with the formula gives an identity, with γ = γ(h):

G(h) = Δ(h − 1, γ) + Δ(h − 1, γ − 1) + μ(h) + D(h, γ + 1), where μ(h) = M(h − 1, γ − 1, γ − 2, γ − 2) − M(h − 1, γ, γ − 1, γ − 1) ≥ 0.

Now take k ≥ 3 where the reach room jumps neither at k nor at k − 1, so a = γ(k) and a − 1 = γ(k − 1), and assume the clean formula at k and k − 1. The identity at k gives

(★) G(k) ≥ Δ(k − 1, a) + G(k − 1) + μ(k).

With no search, the first alternative of (N2) then holds for the following boards:

- the root alone, and the root with a leaf: the gap is exactly G(k);
- one child of the root: the gap is Δ(k − 1, a) ≤ G(k), by (★);
- both children: the gap is Δ(k − 1, a) + G(k − 1) ≤ G(k);
- the root with a child or a grandchild: D(k, a) = 0 and D(k − 1, a − 1) = 0, so the gap is at most G(k) − Δ(i′, a − 1);
- a child of the root with its own child, or with its grandchild when the reach room doesn't jump at k − 2 either and the formula holds there: by the identity at k − 1 and k − 2, D(k − 1, a) + D(k − 2, a − 1) ≤ G(k − 1) − Δ(k − 2, γ(k − 1)), so the gap is at most Δ(k − 1, a) + G(k − 1) ≤ G(k);
- any penny with a leaf below it: the same gap as the penny alone.

Comparing slot values across heights settles more boards:

- One penny of height i < k − 1 has gap Δ(i, a), so (N2) on it is (GD) at k for j = i. At k = 2 to 5 the second alternative never applies to a single penny below the root.
- Two separate pennies of heights i, i′ ≤ k − 1 have gap at most max(Δ(i, a), Δ(i′, a)) + min(Δ(i, a − 1), Δ(i′, a − 1)), from the exact form in rooms a and a + 1. That is at most Δ(k − 1, a) + G(k − 1) ≤ G(k) as soon as Δ(i, s) ≤ Δ(k − 1, s) for s = a − 1 and a.
- Take a penny of height i ≤ k − 1 with its own child, where the reach room jumps at none of the heights i to k and the formula holds at all of them. U only falls as the room grows, and the identity at i gives U(i, γ(i) + 1) ≤ C(i, γ(i)). So D(i, a) ≤ C(i, γ(i)) − C(i, a), and the gap is at most C(i, γ(i)) − C(i, a + 1). (★) at every height from i + 1 to k gives G(k) ≥ G(i) + Σ Δ(m − 1, γ(m)). That is at least C(i, γ(i)) − C(i, a + 1) once Δ(m − 1, γ(m)) ≥ Δ(i, γ(m)) for each m, since γ(m) then runs through γ(i) + 1, …, a.

What is left of (N2) at such k: those comparisons of slot values across heights, the root with a penny three or more levels down that isn't a leaf, and nested pairs whose lower penny is two or more levels below its upper one, below the children (three or more below a child). For these last boards the excesses D two or more rooms above least room don't cancel. `proofs/n2parts.cpp` checks every bound above at k = 2 to 5. The only boards whose bound exceeds G are the root with RRR at k = 4 (bound 42, gap 38, against 40), and at k = 5, a jump height where D(5, 9) = 4, the root with RR, with RRR and with RRRR.

**Slot values across heights and rooms.** Two statements about clean clocks alone would settle the one-penny and separate boards and (GD):

(CM) Δ(i, S) ≤ Δ(i′, S) for i < i′, wherever both clocks are finite: a slot is worth at least as much on a taller tree.

(CV) Δ(h, S + 1) ≤ Δ(h, S) for S ≥ γ(h): a slot is worth less the more slots there are.

Both hold on every exactly known value, heights 0 to 5 in every room (`proofs/slotvalues.py`). (CM) is (GD) at every height at once. Neither is proved in general. Both compare clocks above the least room, where no formula is known and the only general lower bounds are the floors 2N − S and 4N − 1 − 2S. The next paragraphs settle the rooms where the floors decide, reduce (CM) to a statement about the shape of least plays, and test that statement at height 6, where it fails.

**Where (CM) and (CV) are open.** Write θ(h) for the clean threshold (the table above). Below N slots a slot always saves at least two moves: Δ(h, S) ≥ 2 for γ(h) ≤ S < N. Take a clean play that places no node twice, and let T be the time the root is placed. Every node other than the root is held at T and lifted after it: the children of the root are held at T and must be lifted later, and if a node is held at T and lifted after T, its children are held at that lift, and since each was placed only once, before the node itself, each was held all the way from before T to after T. So the play holds N pennies at T. So in fewer than N slots some node is placed twice. Delete one of its lifts together with its next placement. The play stays legal, because holding more pennies never blocks a move, and it needs one more slot and two fewer moves. From θ(h) to N the clock is the floor, so Δ(h, S) = 2 for θ(h) ≤ S ≤ N − 1 and Δ(h, S) = 0 from N on. Hence:

- (CV) holds for every S ≥ θ(h) − 1, since there Δ(h, S + 1) ≤ 2 ≤ Δ(h, S). It is open only for γ(h) ≤ S ≤ θ(h) − 2.
- (CM) holds for every S ≥ θ(i), since there Δ(i, S) is 2, or 0 from N_i on, while Δ(i′, S) ≥ 2 below N_i′ > N_i. It is open only for γ(i′) ≤ S ≤ θ(i) − 1.

The thresholds grow much faster than the least rooms, so the open cases of (CM) pair close heights. There are none with i ≤ 3. For i = 4 the only one is i′ = 5 at 8 slots (10 ≤ 90). For i = 5 they are i′ = 6 at 10, 11 and 12 slots, i′ = 7 at 11 and 12, and i′ = 8 at 12, since γ(9) ≥ 13. For i = 6 they run up to 18 slots. Through height 5 every open case of either statement is a searched value. At height 6 the remaining (CV) comparison is at 17 slots, subject to kernel certification of the finite lower tables below.

**The solo lemma.** Suppose a least clean play of the height-h tree in S slots passes through a board (Z, ∅): Z in one child subtree, with the other subtree and the root empty. Then

Δ(h, S) ≥ d_S(Z) − d_(S+1)(Z), with distances on the height-(h − 1) tree.

In particular, if it passes through the board holding one child of the root alone, then Δ(h − 1, S) ≤ Δ(h, S). Proof: a least clean play places the root once and holds it to the end, so the root hasn't been placed yet. The other subtree's moves before this point go from empty to empty, and deleting them would shorten the play, so there are none. So the moves before this point are a play reaching Z on the height-(h − 1) tree in S slots, which takes at least d_S(Z) moves. Replace them by a play reaching Z in S + 1 slots, which takes d_(S+1)(Z) moves, and keep the rest. The same works at the end of the play. For a board of the root and Z′ after which the other subtree stays empty, the saving is d_(S−1)(Z′) − d_S(Z′), and the two savings add when both boards lie on the same least play. The lemma is only a construction. That is its use: (CM) compares Δ(i, S), whose upper bound needs a lower bound on C(i, S + 1), with Δ(i′, S), and the lemma ties both to the same C(h − 1, S + 1).

Write SOLO(h, S) when some least clean play in S slots passes through one child of the root alone. Wherever the clean formula holds at h, SOLO(h, γ(h)) holds, since the two-switch play starts with a clean play of one child. If SOLO(m, S) held whenever γ(m) ≤ S ≤ θ(m − 1) − 1, (CM) would follow at every height and room. Take an open case i < i′ at S. Each step from m − 1 to m with i < m ≤ i′ either has S ≥ θ(m − 1), where Δ(m − 1, S) ≤ 2 ≤ Δ(m, S), or lies in that range. Chaining the steps gives Δ(i, S) ≤ Δ(i′, S). With the formula at k, the same chain gives (GD) at k from SOLO(m, γ(k)) for m < k, without (CV). (CV) is used nowhere else, since the separate-penny bounds of (N2) need only (CM).

**SOLO fails at height 6.** SOLO holds at the least room at heights 2 to 5. Above it, it fails at height 2 with 6 slots, at 3 with 7, at 4 with 8 to 11, and at 5 with 9 to 11, and holds at 3 with 8 (`proofs/solo.cpp`, `proofs/pbfs.cpp`). All of those rooms have S ≥ θ(h − 1), so (CM) holds there anyway. Through height 5 the range that matters contains only the least room of height 5. At height 6 it is 10, 11 and 12 slots. A search from the root alone in 11 slots (`proofs/pbfs.cpp`) gives C(6, 11) = 783 and puts the board holding one child alone 610 moves from the root. A least play through that board would cost C(5, 11) + 610 = 871, so SOLO(6, 11) is false, and the reduction above can't be used as it stands. The prefix form of the lemma doesn't recover the saving on small boards either. Of the 2,323 boards (Z, ∅) with at most four pennies in Z, 747 lie on least clean plays in 11 slots. The largest gap d_11(Z) − d_12(Z) among them is 4, for instance for the two children of the child, against Δ(5, 11) = 20 (`proofs/solo6.py`). So (CM) for heights 5 and 6 with 11 slots, Δ(6, 11) ≥ 20, that is C(6, 12) ≤ 763, is not settled by the lemma. The same search in 12 slots (8,880,701,374 boards) gives C(6, 12) = 723. So Δ(6, 11) = 60, and both statements hold on every exactly known value at height 6: (CM) as 34 ≤ 218 and 20 ≤ 60, and (CV) as 60 ≤ 218. In 12 slots SOLO fails again: the child alone is 536 moves from the root, and 241 + 536 = 777 > 723. Among 1,122 small prefix boards on least plays the largest gap d_12(Z) − d_13(Z) is 6, for the child of the child with both of its children, against Δ(5, 12) = 16. So the gap Δ(6, 11) − Δ(5, 11) = 40 does not come from any single prefix board. The play draws on the extra slot throughout, in a way the solo lemma doesn't see.

**Getting there before the clean walk.** With eleven pennies the clean
walk first reaches the top on move 383. With twelve it takes 356.
In the [shorter visits](../../monograph/tree_routes.tex), the eleventh
penny goes to 0 on move 369 and the twelfth on move 344. The last
four moves agree. Use 13 and 14 to place a penny on 6, use 5 and 6
to place one on 2, lift 6 again and use that penny on 0. The
[Coq witnesses](tree_clock_tools/checked/Visits.v) check the full
lists including every earlier prefix. That no shorter list exists rests
on the exhaustive search: the kernel check of the lower prices
(T35-DIST) was withdrawn on December 20.

**Thirteen places suffice for 685 moves.** This resolves the requested upper bound of 707. Use the [five walks in both editions](../../monograph/sharing.tex). Label the children of the top by L and R. A and C end with a height-four root alone. B and D visit a height-four root. E visits a height-five root. A reversed walk uses exactly the same boards in reverse order. Each move leaves its own supports unchanged.

| Where | Walk | Room check | Moves |
|---|---|---|---:|
| Left | A on LL, B on LR, place L, undo B | A has 13. With LL and then L held, B still has 11. | 97 + 51 + 1 + 51 = 200 |
| Top | E on R, place the root, undo E | LL, L and the root leave ten for E. | 140 + 1 + 140 = 281 |
| Left | Reverse the first row with C and D in place of A and B | The top stays down. C needs 12 and D needs 10. The two left pennies are on exactly the same spots. | 99 + 52 + 1 + 52 = 204 |

The sum is 685. [Thirteen.v](tree_clock_tools/checked/Thirteen.v) checks the full move list using the existing heap rules. Given the searched value of 723 at twelve slots, the saving is at least 38. The corresponding saving at height five is 241 − 225 = 16. This gives (CM) for this pair conditional on the earlier distances. The witness itself needs none of those lower bounds. That walk alone leaves the lower bound open.

**Eighteen fewer moves by trading places.** The [eleven turns](../../monograph/sharing.tex) use the same supply. The right branch pauses with two pennies down and the left with four. The branches take turns until both roots are occupied at move 326. One more move puts the parent down. Cleaning up takes 340 moves. [Thirteen.eleven_turns](tree_clock_tools/checked/Thirteen.v) checks all 667 moves and the final board. This upper bound improves the saving from at least 38 to at least 56, given the twelve-slot clock.

The [finite lower calculation](tree_clock_tools/slot_bound.md) gives 713, 671, 675, 667, 667 and 667 by smaller branch load. Its minimum matches the walk. At this value the last two savings are 60 and 56, so (CV) holds for this triple. The thirteen-slot saving at height five is 16, giving (CM) here too. The new lower table has a direct computational audit. Its Coq certificate and the remaining comparisons are still open.

**Fourteen places.** Keep place 12 occupied during the middle 399 moves of the previous walk. This saves 29 moves on the first turn and 27 on the last. [Thirteen.keep_twelve](tree_clock_tools/checked/Thirteen.v) checks the new 611-move walk. Keeping seven peaks in the [finite lower calculation](tree_clock_tools/slot_bound.md) gives 679, 631, 617, 615, 611 and 613. The matching bound gives (CV) with equality for supplies 12, 13 and 14. Both differences are 56. The kernel check of the lower table is open.

**Fifteen places.** [Four little trees](../../monograph/sharing.tex) give a 557-move walk. The [nine-peak calculation](tree_clock_tools/slot_bound.md) rules out fewer than 557 moves. The fifteenth penny saves 54 moves against 611. This settles the next local CV comparison by calculation. [Rounding](tree_clock_tools/checked/Rounding.v) proves the lower test conditional on its data. The numerical lower certificates and general inequalities are still open.

**Sixteen places.** The same four little trees can use the extra penny on the second tree. [Thirteen.sixteen_places](tree_clock_tools/checked/Thirteen.v) verifies the resulting 511-move walk. [The finite calculation](tree_clock_tools/slot_bound.md) gives at least 507 with eight peaks and 509 with nine. With ten peaks and the further board splits, the lower bound reaches 511. The sixteenth place saves 46 against 557. That settles the next CV comparison computationally. The numerical lower tables still await kernel checking.

**Seventeen and eighteen places.** [NextTwo](tree_clock_tools/checked/NextTwo.v) proves upper bounds of 491 and 479. [Three temporary lifts](tree_clock_tools/slot_bound.md#lending-a-leaf-for-two-moves) improve 479 to 477. [One peak](tree_clock_tools/slot_bound.md#one-peak-is-enough) gives the exact clean time 473 at eighteen places. The visit threshold forces at least 477 moves at seventeen. Thus the nineteenth place saves four moves, at most the saving from the eighteenth. [Five loans](tree_clock_tools/slot_bound.md#the-clock-at-seventeen) reduce the seventeen-place time to at most 483. Two finite lower calculations give 479. A third, with 67 additional columns recording successive stock reductions, gives 483. The finite minimum is therefore 483, pending kernel verification of the search.

**Sharing room between two fixed walks.** [Weave.v](tree_clock_tools/checked/Weave.v) proves the test in the same passage. Both lists start at zero. Each must fit alone. For every pair of nonempty suffixes, either the first maximum fits beside the second minimum or the second maximum fits beside the first minimum. Necessity follows by looking at the later entry into the two suffixes. For sufficiency keep every remaining load on each side affordable beside the current load on the other. Look at both tails after deleting the current entries. One minimum fits beside the entire opposite tail. Walk to that minimum while the other side waits. This preserves the invariant and shortens the problem. Finish the nonempty side when the other ends. The theorem also verifies the finite test using the largest count since the last dip below each positive threshold. This compares given walks. It does not allow identifying two occupied boards just because the walks use the same numbers of pennies.

From the project root run `python3 research/uncomputation/tree_clock_tools/checked/check.py` and `python3 -m pytest -q tests/test_tree_sharing.py`. The independent test reads the five printed lists, checks each step, matches their positions against the formal witness and compares the sharing rule with a direct search on small lists.

**What (CV) would need.** (CV) asks for a lower bound on C(h, S + 2) − C(h, S + 1), so it can't be reached by constructions alone. It also can't be reached by a recombination argument that works board by board, because distances to other boards are not convex in the room. On the height-3 tree the board {LR, R, RLR, RRL, RRR} takes 21, 19 and 15 moves in 5, 6 and 7 slots. On the height-4 tree, 75 boards fail convexity between 7 and 9 slots and 1,470 between 9 and 11 (`proofs/bconv.cpp`). A proof that recombines a play in S slots and one in S + 2 into two plays in S + 1 has to use that the goal is the root alone. The only general lower bounds above least room are the floors and the split at the last time a subtree is empty, 1 + min(M(h − 1, S, S − 1, S − 2) + M(h − 1, S − 1, S − 2, S − 2), M(h − 1, S, S − 2, S − 2) + M(h − 1, S − 1, S − 1, S − 2)). Both are far below the clock: the split gives 233 against 339 at height 5 with 9 slots.

**Two facts about (N1).** First, the board W in M(k, a, ρ, ρ) can be taken to be the board just after the second play's last root placement. Move the second play's later moves, read backward, to the end of the first play; they keep the root held and fit, since a ≥ ρ. The total is unchanged, and the new board holds both children of the root among at most ρ pennies. So the left side of (N1) is at most d_(ρ+1)(W) − d_(ρ+2)(W) for a board W of that kind that is optimal in ρ + 2 slots. Second, at k = 2, 3 and 4 there are only 2, 4 and 1 boards holding the root among at most ρ pennies and reachable in ρ slots, and their gaps between ρ + 1 and ρ + 2 slots are 0, 2 and 4 (`proofs/wlist.cpp`). That is exactly the sum Σ_(m ≤ k) Δ(m − 1, γ(m)) of the first terms of (★): 0, then 0 + 2, then 0 + 2 + 2. Iterating (★) from G(2) = 2 gives G(k) at least that sum, so at k = 3 and 4, (N1), and even (M′), is (★) iterated. This does not extend directly. At k = 5 there are 154,686 such boards (`mprime 5 10`), and at k = 6 there are 197,617 (166,559 of them holding both children). A proof along these lines would need a description of the boards reachable in the least reach room.

**(GD) at heights 2 to 7, and a chain to 133.** (GD) holds at heights 2 to 5 from the table. At 6 the right side is 1,001 − C(6, 11) = 218, against at most Δ(5, 10) = 34 on the left. At 7, (★) and the formula at 7 give G(7) ≥ Δ(6, 11) + G(6) = 60 + 218 = 278. The first term covers j = 6, and the second covers j ≤ 5, where the left side is at most Δ(5, 11) = 20. In general, if the reach room doesn't jump at k − 1 and the formula holds at k, then (GD) at k − 1 and (CV) give (GD) at k. For j ≤ k − 2,

Δ(j, γ(k)) ≤ Δ(j, γ(k) − 1) ≤ G(k − 1) ≤ G(k),

and j = k − 1 is the first term of (★). So (GD) at 133 follows from (CV) at heights 6 to 131 and the clean formula at heights 8 to 133. Just after a jump (6, 134, …) the chain has to restart, as it does at 6 from the searched values.

**The 3^h + h − 1 pattern** comes from two identities that hold up to height 3 and fail at height 4: C(k, k + 3) = 2·3^k − 1 and R(k, k + 2, k + 1) = 3^k + k. It ends exactly where h + 2 stops being the least reach room.

## Where the lower bounds take over

Assume 1 ≤ S ≤ N and no paid lifts. If more than N slots are available, count only N.

**Reach meets 2N − S exactly when a play places each node once in room S and leaves the root down.** Every play reaching the root makes at least N placements. Subtract the final number held from twice the placements to get the time. Equality requires N placements and a full finish. Conversely, if a place-once play finishes with fewer than S, there was a lift. Omit the last one. The extra penny helps or leaves unchanged the remaining placements, none of which touches that site. The count from that point increases to at most S. Repeat to fill the finish. The peak can rise from six to seven on deleting the fourth move of 3,4,1,3,5,6,2,0. It is the budget of seven that is preserved.

**Clean meets 4N − 1 − 2S exactly when a place-once play can hold both child roots in S − 1 slots without touching the root.** Cut a clean play at the last root placement. Its prefix has placed at least N − 1 nodes and has at most S − 1 occupied. Read the return backwards with the root removed. Its moves use the same children in either direction and it has at most S − 1 occupied throughout. Both trips thus take at least 2(N − 1) − (S − 1) moves. Equality forces the backwards trip to place each nonroot node just once. Conversely, fill such a two-root finish to S − 1 by the previous argument, place the root, then undo the adjusted play beside it. This attains the bound. At height zero the two-root test uses the empty play. At positive heights the first successful stocks for reach and clean are T(h) and 1 + P(h − 1), where T is the least place-once peak for a visit and P the least peak to visit two trees this way and hold both roots.

[Coq verification](tree_clock_tools/checked/CleanFill.v) specializes both directions to every height. [Independent board tests](../../tests/test_tree_fill.py) compare them with shortest paths through height three.

In such a play a lifted node's children stay held for its whole lifetime, and a node that is never lifted has its children held when it is placed. Merging the two subtrees' sequences of held counts in the order of Liu's hill–valley merge (J. W. H. Liu, "An application of generalized tree pebbling to sparse matrix factorization", SIAM J. Algebraic Discrete Methods 8, 1987) gives a recursion for the least peak. It reproduces the searched thresholds (reach 3, 4, 6, 8, 13; clean 3, 5, 7, 9, 13) and predicts reach 18 and 26 and clean 19 and 27 at heights 6 and 7. Plays meeting the bounds there are checked: reach takes 236 moves at height 6 with 18 slots and 484 at height 7 with 26, and clean 469 and 965 with 19 and 27.

**The recursion is exact, so the thresholds are proved.** Three facts about any play that places each node once:

1. Every node below v is placed before v, and after v is placed its subtree only loses pennies.
2. Every lifted node has a nearest ancestor that is never lifted, and the lift comes after that ancestor is placed. Moving each such lift to just after that placement, from the top down, keeps the play legal and never raises the count at any time.
3. After that, the held counts of v's subtree are an interleaving of its two children's sequences, followed by the placement of v and, if v stays, the lifts assigned to it. If v is due to be lifted later, pass the count of pending lifts to its parent.

Order sequences by x ≼ y when a monotone matching of their positions puts x at or below y everywhere. Then ≼ keeps maxima and endpoints, survives appending, and composes: interleavings of smaller sequences can be matched below interleavings of larger ones. The key lemma is that for two sequences cut into hills and valleys, Liu's merge is ≼ every interleaving of them. Moving each sequence straight from a hill to its valley only lowers the profile, and swapping two adjacent segments from different sequences so that the one with the larger drop goes first never raises it, with an explicit matching of seven positions. Sorting by drop gives Liu's order. Liu proved his merge optimal for one fixed set of nodes kept to the end. The choice of which nodes to keep is the extra step, handled by keeping every undominated sequence in the recursion. By induction every place-once play is matched from above by one the recursion keeps, and each of those is realized by a play. So the recursion gives the least peaks exactly:

| h | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|
| reach threshold | 3 | 4 | 6 | 8 | 13 | 18 | 26 | 36 | 52 |
| clean threshold | 3 | 5 | 7 | 9 | 13 | 19 | 27 | 37 | 53 |

Through height 5 these match the exhaustive search, and through height 6 an independent recomputation (`tree_clock_tools/thresholds/burst2.py`). The fixed-list merge now has a [general proof and kernel replay](tree_clock_tools/README.md#who-goes-first). It uses the last high above each lasting floor instead of sorting by adjacent exchanges. The proof still leaves the tree-specific normalization and the arithmetic of the recursion for formal review.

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

### Checking the clean formula through seven

Project each of the recorded optimal clean walks onto its two branches before and after the top move. [The numbered replay](../../tests/test_tree_meeting.py) checks all four paths including every child, budget and endpoint. For the last row it checks the constructed 255-site walk. For height two use the two five-move clean child walks and the three-move visits.

| Height | Stock | Clean child out and back | Other child out and back | Total including parent |
|---|---|---|---|---|
| 2 | 5 | 5 + 5 | 3 + 3 | 17 |
| 3 | 6 | 15 + 17 | 10 + 10 | 53 |
| 4 | 7 | 45 + 53 | 27 + 29 | 155 |
| 5 | 8 | 115 + 155 | 74 + 84 | 429 |
| 6 | 10 | 295 + 339 | 176 + 190 | 1,001 |
| 7 | 11 | 783 + 1,001 | 473 + 531 | 2,789 |

Every summand has a witness. A cheaper clean child in either stock could replace just that path because the endpoint is a singleton. A cheaper meeting of the other two paths could replace both together, even at a different meeting board. [Trade.meeting_cost](tree_clock_tools/checked/Savings.v) proves this last bound by constructing the whole walk. Each saving would violate the corresponding whole-tree minimum. Thus these are equalities in the clean formula, without extrapolation to larger heights.

## What is still open

These are exact values for heights up to 6 (at height 6 with 9 to 12 slots), a reach split proved at every height from 2 on, a clean formula proved to height 7, (GD) proved at heights 2 to 7, and the thresholds where the lower bounds take over, proved at every height. Three things would finish it:

1. A proof of (N1), or of (N2), at every height k ≥ 7, which makes the clean formula exact at every height, and with it the claim that some optimal clean play at least clean room switches at most twice. Just after a jump it also needs (GD) at k. The formula is proved to height 7 ((N1) and (N2) are checked to k = 5), and at every height not just after a jump it is already proved against all plays except the exceptional ones. (N1) is the leaner target: one inequality between two-segment values and clean clocks at each height. At k = 3 and 4 it is (★) iterated over the few boards reachable in the least reach room (see the two facts about (N1)), but from k = 5 on there are too many such boards to list. Of (N2), the boards listed above are proved from the formula one and two heights down, with no search, wherever the reach room doesn't jump; the single pennies are (GD) at k, and the single and separate pennies follow from (CM) in two rooms. Left are the root with a penny three or more levels down that isn't a leaf, and nested pairs set two or more levels apart below the children, where the excesses D above least room don't cancel. The two-segment values M still come from search one height down; a fully recursive form needs more segments.
2. Settle the stronger comparisons for extra room. The minimum-stock visit formula now follows independently. (CM) and (CV) compare clean clocks above least room, where only the floors are known in general. They are settled by the floors outside the rooms γ(i′) ≤ S ≤ θ(i) − 1 and γ(h) ≤ S ≤ θ(h) − 2, and they hold on every searched value inside those rooms. (CV) is needed only through the chain for (GD), which (CM) replaces. The solo lemma would give (CM) from SOLO in the rooms γ(m) ≤ S ≤ θ(m − 1) − 1. SOLO is false at height 6 with 11 and 12 slots, where prefix boards of at most four pennies give savings of only 4 and 6, against Δ(6, 11) = 60, so a proof of (CM) needs another source of the saving. The finite optima through C(6, 16), the seventeen-place witness and [the visit threshold argument](tree_clock_tools/slot_bound.md#one-peak-is-enough) settle (CV) at height six, subject, as above, to kernel certification of the finite lower tables (TREE-SLOT). The [five-loan calculation](tree_clock_tools/slot_bound.md) gives 483 at seventeen.
3. The same with marks. [Room, time and marks on trees](tree_marks/README.md) gives the exact trade-offs to height six, the exact one-mark clean for wide enough rooms, and block laws that hold on every computed row but are not proved in general.
