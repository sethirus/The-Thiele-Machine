# One move can wait

Take the complete height-five tree and ten places. Number the root 1
and give each node i children 2i and 2i+1. Before the root goes down, the
two branches have no common move. They do share the ten places.

| Marks allowed | Best with each branch in one block | Best visit | Left moves before waiting | Right moves |
|---:|---:|---:|---:|---:|
| 1 | 130 | 128 | 68 | 58 |
| 2 | 120 | 118 | 58 | 58 |
| 3 | 118 | 116 | 58 | 56 |

Stop on the left with just 4 and 5 held. We could place 2 now.
Wait instead. The right branch needs eight places at its busiest
and keeps six at the end. Then place 2 and 1. Had we placed 2 before
starting on the right, we would have needed eleven places. Running
the same right branch first would leave only four for a left branch
that needs all ten. The exact numbered moves are in [Visit10.v](Visit10.v).

Could a different pair of uninterrupted plays be faster? Call the least
cost of reaching the height-four root in S places with at most j held
at the finish and at most a marks R(S,j,a). For e available marks, minimize

    R(10,j,a) + R(10-j,9-j,e-a) + 1

over 1 ≤ j ≤ 4 and 0 ≤ a ≤ e. Either branch can be first by symmetry.
Its actual final load is one of these j since the second needs at least
six places even with paid lifts. Every two-block visit is therefore
bounded below by this minimum. Conversely each finite pair fits, even
if the first branch finishes lighter than j. The second cap reserves
a place for 1. The four choices of j give 8, 12 and 16 pairs respectively.
[The independent check](../../../tests/test_mark_turns.py) reads all of them
directly from the height-four tables and checks the unrestricted minima
against the height-five search. [The search replay](clocks.md) supplies
the finite distance checks. Coq checks the three upper witnesses.

## When can two given plays take turns?

Write each branch's occupied counts in order, including the opening zero.
Each must fit by itself, and the final counts must leave one place for
the parent. For every pair of nonempty suffixes X and Y, require

    max X + min Y ≤ S   or   min X + max Y ≤ S.

If both fail, the later of the two peaks would find too many places
already taken on the other side. Sufficiency follows from the reverse
step in [Weave.v](../tree_clock_tools/checked/Weave.v).
[JoinVisit.v](JoinVisit.v) proves the passage between counts and actual
moves. Before the first root placement, each move belongs to one branch.
Projecting preserves legality and partitions the ticks and marks.
Conversely the other branch cannot change a move's children or occupied
site. At a placement the count after the move guarantees a free place
just before it. Thus a legal interleaving of counts realizes the given
moves with the same costs and endpoints. If each child root is held at
the end, one more placement visits the parent.

This test works for any height and mark budget. It decides compatibility
of specified plays. It leaves open which pair minimizes a clean finish,
where work after the parent placement also counts.
