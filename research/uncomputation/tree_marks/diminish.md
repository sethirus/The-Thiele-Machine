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

## What it leaves open

* Rooms with 3s ≤ 2a: here the floors alone don't decide the first
  comparison.
* Comparisons starting at one or more marks in rooms below a + 1,
  where the exact time with two or more marks is not known in general.
* First visits (reach) rather than clean finishes.
* The premise `targets` in rooms below 2^(h+1) + 1. It is a statement
  about the unmarked game one height down.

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
