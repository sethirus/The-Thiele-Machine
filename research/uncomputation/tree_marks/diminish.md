# The first mark comparison at every height

MARK-SPEED asks whether each extra mark saves no more time than the one
before. Write t₀, t₁ and t₂ for the least times to clean a complete
binary tree of height H ≥ 2 in s places with at most zero, one and two
marks. Put a = 2^H, so the tree has N = 2a − 1 sites.
[Diminish.v](Diminish.v) proves, for every height:

    t₁ − t₂ ≤ t₀ − t₁   whenever 3s ≥ 2a + 1,

and, once s ≥ a + 1, that every budget of at least one mark takes
exactly 2N − 1 moves, so every later comparison holds as well. Both need
the premise of [Splice.exact_time](Splice.v): unmarked schedules one
height down that reach their floors (`targets`). The note on
[one-mark gaps](gaps.md) says when those exist.

## Why

Three facts decide the comparison.

* **No marks.** With nothing paid, the whole tree is one group of the
  [gap proof](gaps.md). Every site beyond the room is placed twice, so
  t₀ ≥ 4N − 1 − 2s (`unmarked_floor`).
* **Any marks.** Every site is placed and every site but the root is
  lifted, so t₂ ≥ 2N − 1 (`clean_floor`).
* **One mark.** t₁ = 2N − 1 + 2X with X = max(2a − 2s, a + 1 − s)
  (`Splice.exact_time`).

So t₁ − t₂ ≤ 2X and t₀ − t₁ ≥ 2(N − s − X). The second is at least the
first when 2X ≤ N − s. For the first term of X this is 3s ≥ 2a + 1; for
the second it is s ≥ 3. With s ≥ a + 1, X = 0, so one mark already
reaches the floor.

Both floors are proved here in the same move model as the one-mark
result (`gplay` on `tpreds`), for every height.

## The premise in a large room

[BigRoom.v](BigRoom.v) proves the premise `targets` outright at every
height once s ≥ 2^(h+1) + 1 (`targets_big`). The room then holds every
site of the tree one height down, so both plays are direct: place every
site from the last index down to 1, then lift sites 2, 3, …, n in order.
So in those rooms the one-mark time is exact (`one_mark_time_big`), every
budget of one or more marks gives the floor 2(2a − 1) − 1
(`marks_after_the_first_big`), and every later saving is at most the one
before it (`savings_vanish_big`), with no premise left. A room one site
smaller breaks the proof.

## The premise from half the leaves

[LeafDrop.v](LeafDrop.v) proves `targets` in every room of at least
2^h + 1 pennies, and at least 4 (`targets_from`). A leaf is dropped as soon
as its parent is placed and put back just before its parent is lifted.
Leaves are always free to place and lift, so each dropped leaf saves one
penny for two moves, which is the floor's own exchange rate. Dropping the
highest leaves first keeps every board a union of index intervals.

So, with no premise:

* `one_mark_time`: on the tree of height h + 1, in every room of at least
  2^h + 1 pennies (more than half the leaves) and at least 4, the fastest
  clean play with at most one mark takes exactly Splice.price moves. The
  35 measured rows in that range agree.
* `first_comparison`: wherever 3s ≥ 2a + 1 and s ≥ 4, the second mark
  saves no more than the first. That is the whole range of
  `second_mark_saves_no_more` except the one room h = 1, s = 3, where
  `targets` is false (two pennies cannot place the root).

A room of 2^h breaks the proof.

## First visits in a room as large as the leaves

[ReachRoom.v](ReachRoom.v) settles the visit side in those rooms. Every
site must be placed and every placement not still on the final board
lifted again, so every visit to the root, with any number of marks,
takes at least 2N − min(S, N) moves (`reach_floor`). Once S is at least
the number of leaves, the leaf-dropping fill meets that floor with no
mark (`reach_build`). So the least visit time is the same at every
budget and every extra mark saves nothing (`reach_savings_vanish`). The
25 measured visit rows in that range agree.

## First visits far below the leaves

[ReachSplit.v](ReachSplit.v) meets the visit floor with no mark in much
smaller rooms. Split the tree at a depth d, with m = 2^d sites at that
depth. For each of them in turn, place its whole subtree from the bottom
up, then lift everything under it from the top down, leaving it alone.
Then place the top d levels. Every site is placed once, and the board
never holds more than the larger of 2m − 1 and m − 1 plus the size of one
subtree below depth d.

A play that places every site once and ends with fewer pennies than the
room can drop its last lift, because only placements of other sites
follow it (`omit`, `fill_more`). So the construction gives a visit of
exactly 2N − S moves in every room S from its peak up to N
(`split_reach`). With `reach_floor` that is the least visit time at every
budget (`split_exact`), so every extra mark saves nothing
(`split_savings_vanish`).

The best depth is half the height, rounded up. It covers every room of
at least 3 · 2^t − 2 on a tree of height 2t (`even_height`) and at least
2^(t+2) − 1 on a tree of height 2t + 1 (`odd_height`). For heights 2 to 7
that is 4, 7, 10, 15, 22 and 31 places, against 4, 8, 16, 32, 64 and 128
leaves. The 32 measured visit rows in that range agree. A visit one move
below the floor, or the odd-height room one place lower, fails to
compile.

## First visits from the thresholds up, at heights 2 to 7

[VisitBridge.v](VisitBridge.v) closes the gap at the heights where the
visit thresholds are proved. The clock tools play the same game as
toggles on a heap-numbered board, and their proofs give the least room
in which an unmarked visit meets the floor: 4, 6, 8, 13, 18 and 26
places at heights 2 to 7 (`Totals.v` and `Least.v` in
[the clock tools](../tree_clock_tools/checked)). Toggling node i there
is placing or lifting site i + 1 here, with the same children, the same
room and no mark, so the two models have the same unmarked visits
(`forward`, `backward`).

So at heights 2 to 7:

* `savings_from_thresholds`: in every room from the threshold to N, the
  least visit time is 2N − S at every number of marks, and every extra
  mark saves nothing.
* `misses_below_thresholds`: in every smaller room, every unmarked visit
  takes more than 2N − S moves.

At any height, `visit_savings_vanish` gives the same from any room
where the clock tools' unmarked visit meets the floor. The 35 measured
visit rows at or above the thresholds agree, and the 9 measured unmarked
visits below them all miss the floor. A height-six threshold one place
lower fails to compile.

## Every budget from half the leaves to the leaves

[HalfRoom.v](HalfRoom.v) settles clean plays at every number of marks
in the rooms just below the earlier ones. Take a tree with 2q leaves,
q = 2^(h−1) and h ≥ 3, so N = 4q − 1 sites, and a room q + 1 ≤ S ≤ 2q.
Write u = (2q − 1 − S)⁺, v = 2q + 1 − S and w = (q + 3 − S)⁺, and let the
excess be

| marks m | excess z(m) |
| --- | --- |
| 0 (floor only) | 4q − 1 − S |
| 1 | u + v |
| 2 | min(v, u + w) |
| 3 | w |
| 4 or more | 0 |

* `half_lower`: every clean play with at most m marks takes at least
  2N − 1 + 2z(m) moves. The proof runs the group charge of
  [Zones.v](Zones.v) (`tree_gap`) with three facts about the charge
  table one level down: a child with no mark is one open group of
  2q − 1 sites, a child with one mark is either open with at least
  q + 1 sites or closed whole at a cost of u, and every row has at least
  one open site (`half_bound`).
* `half_upper`: for every m ≥ 1 there is a clean play with at most m
  marks that meets that floor. One mark is `one_mark_time`. With two,
  the left child is cleaned with no mark and the right child keeps one
  grandchild visited, cleans the other and lifts it with a mark
  (`right_one`). With three, the left child gets the one-mark play
  instead. With four or more, both grandchildren on the right are
  cleaned and lifted (`right_two`). They are joined by `splice2`, the
  splice of Splice.v with marks allowed on the left and any return on
  the right.
* `half_exact`: so with m ≥ 1 marks the least clean time is exactly
  2N − 1 + 2z(m).
* `half_savings_shrink`: for every m, the saving from the (m + 2)nd mark
  is at most the saving from the (m + 1)st, the first comparison
  included (there the no-mark time is only bounded below, which is
  enough).
* `height3_exact` and `height3_savings_shrink`: the same at height 3,
  where the grandchildren are too small for the leaf-dropping visit.
  There the lower bound is the same and the 16 plays (rooms 5 to 8,
  one to four marks) were found by search and are checked move by move
  inside the proof.

Every play built here is a split: the left child is cleaned on its
own, the right child goes out and back, and at the turn the root is
placed and the left child lifted with a mark. So in these rooms the
marked clean split of [the README](README.md#laws-found-in-the-data)
holds at every budget.

The 12 measured rows in that range agree at every listed budget. A
three-mark excess one higher fails to compile.

## The first comparison below half the leaves

[SmallRoom.v](SmallRoom.v) proves the comparison starting at zero marks,
t₁ − t₂ ≤ t₀ − t₁, in rooms of at most half the leaves. Write a for the
leaves of the tree and N = 2a − 1 for its sites.

* **Two marks.** Two paid sites start two groups besides the root's
  group. Every site is in one group, and each paid site is also counted
  in the group above it, so the three sizes add to N + 2. The shortages
  above the room therefore add to at least N + 2 − 3s, and two marks take
  at least 2N − 1 + 2(2a + 1 − 3s) moves (`two_marks_small`, from the
  group bound of [Zones.v](Zones.v)).
* **The comparison.** When 3s ≤ 2a + 1 and one mark is exact, the three
  floors add up with no slack. The unmarked floor is 4N − 1 − 2s and the
  one-mark time is 2N − 1 + 2(2a − 2s). So 2t₁ ≤ t₀ + t₂ wherever the
  one-mark time is exact (`first_comparison`). Above 3s = 2a + 1,
  [Diminish.v](Diminish.v) already gives it.
* **When one mark is exact.** The premise `targets` asks for an unmarked
  clean play one height down at its floor, and a first visit one height
  down at its floor. The clean play is built from two first visits two
  heights down (`clean_of_reaches`). Visit the left child at its floor,
  visit the right child beside it, place the parent, then undo both
  visits in reverse with the parent held. It places again only the sites
  the two visits lifted, so it meets the unmarked clean floor one height
  down. The visit floors come from
  [ReachSplit.v](ReachSplit.v), and from [VisitBridge.v](VisitBridge.v)
  at heights 2 to 7 (`best`).

So on the tree with 2^H leaves the second mark saves no more than the
first in every room from max(2·best(H − 2) + 1, best(H − 1) + 2) up to
half the leaves (`first_comparison_small`). [HalfRoom.v](HalfRoom.v)
covers the rooms above half the leaves.

| Height | Rooms newly covered |
|---|---|
| 5 | 13 to 16 |
| 6 | 17 to 32 |
| 7 | 27 to 64 |
| 8 | 37 to 128 |
| 9 | 53 to 256 |
| 10 | 93 to 512 |
| 11 | 127 to 1,024 |
| 12 | 189 to 2,048 |

At height 4 the range is empty. The least room grows like 2^(H/2), so the
fraction of rooms left out shrinks with the height. None of the measured
rows lies in the new ranges. All 42 measured clean times with two marks
are at or above the new floor, and all 39 rows with three measured times
satisfy the comparison.

## Later comparisons where the middle time meets its floor

[Spine.v](Spine.v) extends the argument to every budget. In a room of s
on a tree with N sites, write F(m) = 4N − 1 + 2m − 2(m + 1)s.

* **The group floor.** With m marks the m + 1 groups hold every site
  once and each paid site twice, so their shortages add to at least
  N + m − (m + 1)s. Every clean play with at most m marks takes at
  least 2N − 1 + 2(N + m − (m + 1)s) moves, which is F(m) whenever it
  is above 2N − 1 (`marks_floor`).
* **The comparison.** F drops by the same 2(s − 1) at every mark. So
  wherever the middle time t₍ₘ₊₁₎ equals F(m + 1), the floors at m and
  m + 2 give t₍ₘ₊₁₎ − t₍ₘ₊₂₎ ≤ tₘ − t₍ₘ₊₁₎ (`comparison_at`). Only
  the middle time has to be known.
* **The spine.** The middle time meets its floor along the left edge
  of the tree (`spine_step`, `spine`). Clean the left child with m
  marks at its floor, visit the right child at its floor in two fewer
  places, place the parent, pay to lift the left child, and undo the
  visit (`HalfRoom.splice2`). The bottom of the spine is an unmarked
  clean play at its floor, built from two first visits as above.

On the tree with 2^T leaves, the comparison with middle budget k
therefore holds in every room from max(2·best(T − k − 1) + 1,
best(T − 1) + 2) up to 2^(T − k + 1) − 1 (`comparison_small`). The
first comparison is the case k = 1. In rooms of at most half the
leaves:

| Height | k = 2 | k = 3 | k = 4 | k = 5 |
|---|---|---|---|---|
| 5 | 10 to 15 | | | |
| 6 | 15 to 31 | 15 | | |
| 7 | 20 to 63 | 20 to 31 | | |
| 8 | 28 to 127 | 28 to 63 | 28 to 31 | |
| 9 | 48 to 255 | 48 to 127 | 48 to 63 | |
| 10 | 65 to 511 | 65 to 255 | 65 to 127 | |
| 11 | 96 to 1,023 | 96 to 511 | 96 to 255 | 96 to 127 |
| 12 | 129 to 2,047 | 129 to 1,023 | 129 to 511 | 129 to 255 |

All 211 measured clean times are at or above the group floor. Two
measured middle times lie in the new ranges, at height 5 with 10 and
11 places and two marks (195 and 189), and both equal F(2).

## A lower base from the clean thresholds

The clock tools prove the least room in which an unmarked clean play
meets its floor at heights 2 to 7: 5, 7, 9, 13, 19 and 27 places.
[CleanBridge.v](CleanBridge.v) carries those plays into this game, the
same way [VisitBridge.v](VisitBridge.v) carries the visits. Their room
test only asks that the plan fit, so the floor holds in every larger
room as well (`cleans_more`, `clean_at`).

That gives the spine a lower base at those heights. On the tree with
2^T leaves the comparison with middle budget k holds in every room from
max(cfloor(T − k), best(T − 1) + 2) up to 2^(T − k + 1) − 1
(`comparison_low`). Here cfloor is the clean threshold at heights 2 to
7 and 2·best(B − 1) + 1 above. The first comparison gains the rooms
below:

| Height | First comparison, from |
|---|---|
| 4 | 8 (one room, half the leaves) |
| 5 | 10, was 13 |
| 6 | 15, was 17 |
| 7 | 20, was 27 |
| 8 | 28, was 37 |

Later budgets and greater heights are unchanged, since there the visit
bound best(T − 1) + 2 already decides. Five measured middle times lie in
these ranges, at height 4 with 8 places and at height 5 with 10 and 11
places, and all five equal the group floor.

## What it leaves open

* Rooms of at most half the leaves (S ≤ q): the exact clean times at
  every budget, and the shrinking savings outside the ranges of
  SmallRoom.v, Spine.v and CleanBridge.v. Those ranges stop where the spine's
  conditions fail: its base needs two first visits at their floors, and
  each level needs a first visit at its floor in two fewer places. The
  measured times meet the group floor in some rooms below the ranges
  too, at height 5 with 10 and 11 places and one mark.
* First visits (reach) in rooms below the thresholds at heights 2 to 7,
  and below the bounds of ReachSplit.v at greater heights. In the rooms
  below the thresholds marks do save time, and the shrinking savings
  there are unproved.
* The premise `targets` below the rooms of SmallRoom.v, and the one
  room h = 1, s = 3 of the first comparison.

The proved statements agree with all 31 measured clean rows they cover
in [frontiers.txt](frontiers.txt).

## Replay

```sh
python3 research/uncomputation/tree_marks/check_diminish.py
```

It compiles the proofs in an empty directory, checks each module's
assumption reports and reruns coqchk. It then confirms that a floor one
move too high fails to compile, and compares the statements with the
measured rows.
