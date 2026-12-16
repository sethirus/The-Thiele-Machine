# Can eight places and three marks finish sooner than 753 moves?

At height six the tree has 127 sites. The answer is no. One can get to
the root in 450 moves at that price. Getting everything else off the
table takes a different calculation. These are the first five budgets
at the same stock.

| Marks allowed | First visit | Root alone |
|---:|---:|---:|
| 0 | impossible | impossible |
| 1 | 672 | impossible |
| 2 | 508 | impossible |
| 3 | 450 | 753 |
| 4 | 404 | 589 |

[The play](ShortFoot.v) numbers the children of site v by 2v and 2v+1.
It pays on moves 668, 673 and 676, lifting sites 62, 2 and 6. The
chapter's 923-move construction suffices for its own question about
the number of marks. The shorter play attains the clock bound as well.

## Why the search can stop expanding some routes

Take two walks to the same board. If the earlier walk cost no more,
append to it any legal continuation of the later walk. Each subsequent
board, fee and availability of space is unchanged. We can therefore
process walks in order of time, keeping the cheapest arrival at each
tick only if it improves the previous price. A board can reappear.
For example, a late free route still matters even after a fast paid one.

[Frontier.deadline](Frontier.v) proves equivalence at **every** time
and price limit up to the budget. An expansion comes from the start or
a previous expansion and one edge. Every offer is matched or beaten by
an expansion. Induction on the original walk now supplies an expansion
at the goal, in time and within budget. Conversely each expansion is
a walk. The theorem also works for the instruction costs of the base
machine, via `word`. The edge price used here is one for a lift with a
missing child and zero otherwise. No other operation with a missing
child is allowed. In particular there is no charge for visiting a root.

[The graph](clocks.cpp) has one vertex per board up to independent
exchanges of siblings. See [the orbit argument](census.md) and
[the shared indexing code](orbits.hpp). Generate one arc for every
lift, with its actual fee. Reverse exactly the free arcs for placements.
This enumerates both directions of every legal free move, including
moves to a full board. At height six and stock eight there are
13,188,337 vertices and 136,060,292 arcs counting duplicates.
A move changes the parity of the load, so the current layer cannot
send a lower price into itself. All proposals to the next layer are
combined before that layer is processed. Each expansion strictly
decreases a finite price or replaces the initial infinity. When the
queue empties there can be no further improvement.

For an out-and-back question give the board a second copy. Cross to it
once, for no mark, at a root visit meeting the prescribed load cap and
fitting the return room. The other steps in the second copy respect
that room. Count the crossing as one step, then subtract one at the
empty finish. Inserting and deleting the crossing give both directions.
Use load plus copy number for parity. A paid lift still has no reverse
arc. Turning around does not grant a free placement.

## What to replay

Run `python3 check_clocks.py` here. The older searches in [pm4](pm4.cpp)
and [pmM](pmM.cpp) iterate over budgets first. The new program uses no
old distances as input. It compares the entire output, including each
load cap and each count of improved and reachable vertices, to the
46 original files and all 232 return files. The 225 main budgets include
215 finite clean answers. Two stocks stop before both final floors.
[The reader](load.py) leaves unmeasured budgets open unless the relevant
endpoint has reached its counting floor.

The numerical exclusions use exhaustive C++ execution. The kernel
checks the general pruning argument, the formulas comparing two room
budgets, and the particular 753-move witness in the chapter's move
relation. It does not certify the C++ implementation. The [regressions](../../../tests/test_mark_clocks.py)
also search small trees as numbered boards with explicit prices and
independently replay all 753 moves. Agreement of the two block costs
on measured cases leaves the all-height decomposition open.
