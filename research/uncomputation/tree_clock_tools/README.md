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

The direct proofs and the reduction to (N2) and (GD) use four more checks, built from `proofs/` with `g++ -O3 -march=native -o NAME NAME.cpp`:

* `lonepenny K` prints the least reach room of height K and the least room in which the root is reachable from a lone penny at each depth (fact (\*)); `lonepenny K S` only checks that no lone penny reaches the root in S slots. `lonepenny 5` takes seconds and `lonepenny 6 8` about a minute.
* `n2check K a` checks (N2) at height K with a = ρ(K) + 1: `n2check 2 5`, `n2check 3 6`, `n2check 4 7`, `n2check 5 9` (the last takes about a minute).
* `exceptional H S` gives the least exceptional clean play (the subtree that starts first fills all S slots and empties first after the root is placed): `exceptional 3 6`, `exceptional 4 7`, `exceptional 5 8` print 61, 161 and 467.
* `exbound K rho` evaluates the lower bound of step 6 for those plays at height K + 1: `exbound 2 4`, `exbound 3 5`, `exbound 4 6` print 55, 161 and 465.

The one- and two-penny forms, the per-board bounds of (N2), and the slot-value comparisons (built the same way from `proofs/`):

* `pairs K S0 S1` checks, on a height-K tree in every room from S0 to S1, that one penny costs C(i, S), two separate pennies cost the better sequential order, a leaf below a penny costs C(i, S) − 1, and two nested pennies cost at least C(i, S) − C(i′, S − 1); it also counts the nested boards where that bound is exact. `pairs 2 4 8` and `pairs 3 5 16` take seconds, `pairs 4 6 32` about six minutes, `pairs 5 8 11` about five.
* `n2parts K a` prints C, M, U and the defects D at height K, then for every board of one or two pennies checks its gap against the bound proved for its shape and lists the boards whose bound exceeds G = C(K, a) − C(K, a + 1): `n2parts 2 5`, `n2parts 3 6`, `n2parts 4 7` are instant, `n2parts 5 9` takes about a minute.
* `python3 proofs/slotvalues.py` checks (CM) and (CV) on every exactly known clean clock (heights 0 to 5, using the floors above the searched rooms), prints Δ(h, S), and checks (GD) at heights 2 to 7.

The slot-value analysis (where (CM) and (CV) are open, the solo lemma, and its failure at height 6), built from `proofs/` the same way (`pbfs` needs `-pthread`):

* `solo h s` (h ≤ 5) says whether some least clean play in s slots passes through one child of the root alone (SOLO), and gives the largest gap d_s(Z) − d_(s+1)(Z) over boards (Z, ∅) on least plays and the matching suffix gap, against Δ(h − 1, s). `for s in 5 6; do solo 2 $s; done`, `solo 3 6`, `solo 3 7`, `solo 4 7` … `solo 4 11` and `solo 5 9`, `solo 5 10` take seconds; `solo 5 11` about two minutes.
* `pbfs H S FROM TO` is the search of `tree_clock.cpp`, run on all cores and in chunks, from one board to several (`@FILE` reads one goal per line, `STOPLAST=1` stops when the last goal is found). `pbfs 6 10` gives 1,001 in about five minutes, and `pbfs 5 11 root child` gives 210, so SOLO(5, 11) fails (61 + 210 > 261).
* The height-6 check, run from `proofs/`:

  ```sh
  python3 gentargets.py 5 4 L > z6.txt; (cat z6.txt; echo empty) > g6.txt
  python3 gentargets.py 5 4 > z5.txt; (cat z5.txt; echo root) > g5.txt
  STOPLAST=1 ./pbfs 6 11 root @g6.txt > r6s11.out    # about an hour on four cores: C(6,11) = 783, child alone at 610
  for s in 11 12; do ./pbfs 5 $s empty @g5.txt > d5s$s.out; done
  python3 solo6.py r6s11.out d5s11.out d5s12.out      # 747 prefix boards on least plays, largest gap 4
  ```

  `gentargets.py K m [P]` lists the boards of a height-K tree with at most m pennies up to the swaps, with the prefix P on every path. The same three runs in 12 slots (`pbfs 6 12 root @g6.txt`, about four hours; `pbfs 5 12` and `pbfs 5 13`) give C(6, 12) = 723, the child alone at 536, and 1,122 prefix boards with largest gap 6. `pbfs` now expands each layer in chunks of 2^21 boards, so the 12-slot run stays under 5 GB. The outputs of all five runs and the goal files are kept in `proofs/h6runs/`; `cd proofs/h6runs; python3 ../solo6.py <(zcat r6s12.out.gz) <(zcat d5s12.out.gz) <(zcat d5s13.out.gz)` reproduces the 12-slot analysis without searching.
* `bconv K s0 s1` counts boards whose distance is not convex in the room: `bconv 3 5 9` (one board), `bconv 4 6 12`.
* `lbm h s0 s1` evaluates the lower bound from the split at the last time a subtree is empty: `lbm 4 7 11`, `lbm 5 9 11` (233, 217, 213 against 339, 295, 261).
* `wlist K rho` lists the boards holding the root among at most rho pennies reachable in rho slots, with their gaps between rho + 1 and rho + 2 slots: `wlist 2 4`, `wlist 3 5`, `wlist 4 6`; `wlist 6 9 0` counts the 197,617 at height 6.
* `python3 proofs/slotvalues.py` now also prints the rooms where (CM) and (CV) are not settled by the floors.

## When a play proves its own minimum

Give the player a fixed pile of pennies and allow no marks. Count one move
for a placement or a lift. There are two different finish lines. For a
visit we want a penny at the root. For a clean finish we want it there alone.

| Height | Places for visit | Moves | Places for clean finish | Moves | Visit with the clean stock |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 6 | 24 | 7 | 45 | 23 |
| 4 | 8 | 54 | 9 | 105 | 53 |
| 5 | 13 | 113 | 13 | 225 | 113 |
| 6 | 18 | 236 | 19 | 469 | 235 |
| 7 | 26 | 484 | 27 | 965 | 483 |

Each of the fourteen distinct entries for a given height, job and stock
meets its lower bound. The height-five visit appears twice.

A tree with N places needs at least N placements before we have its root.
With S pennies at least N − S lifts must already have occurred. That gives
2N − S moves. For a clean finish cut at the last placement of the root.
By then all N − 1 other places have been visited, with at most S − 1 still
occupied. The work before that placement took at least 2N − 1 − S moves.
Read the rest backwards with the root held. We must get both children
again, so the same count applies. The total is at least 4N − 1 − 2S.

Try height three. The 23 moves before placing the root use six places.
Reversing all 23 after placing the root uses seven and takes the clock to
47. The last lift removed a penny that nothing later needed out of the
way. Leave it down. The shorter outward walk still fits in six, as the
list confirms. Reverse those 22 moves with the root held and we finish
in 22 + 1 + 22 = 45. The extra place also lets us reach in 23.
At height five the original 112 moves already fit in twelve before we
place the root. No lift needs to be omitted.

[Fast.v](checked/Fast.v) gives the five outward lists before the root,
numbering from zero with children 2v + 1 and 2v + 2. Use the listed
prefix followed by zero for the first visit column. For the last two
columns omit the last lift at heights 3, 4, 6 and 7, at positions 22,
53, 233 and 482 counting from one. Follow the resulting prefix by zero
and, for the clean finish, by the reversed prefix. Check both children
before each move and count occupied places after it. The formal checker
may carry an upper bound on the count. A legal placement adds at most
one. On a lift the removed place together with all remaining occupied
places was present just before it. Subtracting one from the upper bound
is therefore safe. Start at zero.

Run `python3 research/uncomputation/tree_clock_tools/checked/check_fast.py`
from the project root. Run `python3 -m pytest -q tests/test_tree_mirrors.py`
to replay the Coq lists as sets and compare the two longest original
visits with the saved files. These calculations show sufficiency at the
stated stocks. Showing that a smaller stock misses its own floor requires
a separate proof.

## What goes wrong with a single arrival time

Give the player an extra privilege. In a branch, exchange the position
for any other position with the same card. The card shows whether its root
is held, the number down and the first arrival times at several stocks.
The player can still make every legal move. A lower bound for this player
therefore holds for an ordinary player. A winning card route alone cannot
supply an upper bound. See [the proof and worked plays](../../../monograph/tree_labels.tex).

From this directory run

```sh
python3 checked/check_layers.py
python3 checked/check_layers.py --nine
```

The first command checks eight pairs of claims. The second includes the
larger height-five case with nine slots. Allow several GB of memory and
several minutes for that run. All generated layers live in a temporary
directory. Each command compiles the heap rules, coverage proof, proposed
layers and actual numbered plays, checks assumptions and runs coqchk.
For the extra case, use six arrival columns below the root and one at
the root. There are 730,814 ordered lines at the top. The minimum visit
is 161 and the minimum clean finish is 339. The move lists in
[Nine.v](checked/Nine.v) count from zero. The independent heap replay is
in [test_tree_profiles.py](../../../tests/test_tree_profiles.py).

## When a whole column of times still misses a turn

At height five with eleven slots, even including every smaller stock
gives a 123-move visit on cards, two ticks short of a real visit.
The following experiment tests a different summary.

```sh
python3 checked/try_profiles.py 5 11
```

Use cards only up through the grandchildren. In a child of the root,
keep its own penny and the two grandchild cards. For each way to get
there, write down its length and, for each count from one up to the
present count, the largest load since the last dip below that count.
Throw away a slower route only if the surviving one ends at the very
same position in this description and has no greater load at any
threshold. Appending a step preserves that order. A return to the
empty branch can be cut out altogether.

For a clean finish, join an outward and a reversed return route at the
same position in each child before forgetting the position. The return
has one fewer slot because the root stays down. Earlier placements and
lifts of the root can be deleted in pairs since no child needs it.
Compare the two children by the [two-list test](../../../monograph/sharing.tex)
in each direction. In the visit problem we need only the outward routes.

This experiment gives 125 and 261, agreeing with the direct search.
The [interleaving proof](checked/Weave.v) treats fixed lists. To prove
the times we also need to know that every actual walk is covered. The
independent checks below do that for height five.

[Profile.v](checked/Profile.v) proves the part about replacing a prefix.
At each positive threshold the new maximum is the larger of the old
maximum and the new load, or is forgotten on a dip. Both updates preserve
the order between two profiles. Suppose the cheaper prefix has never
emptied since starting. Then its entry for one also bounds every load
along that prefix. We can append the same continuation and, by the
two-list test, still fit alongside any partner that fit before. This is a
claim about loads. The caller needs the same endpoint to know the
continuation is legal.

For the exception, compare 0, 1, 2, 1, 0, 1 with 0, 1. Both report
one at threshold one and nothing higher. With a partner that stays at
zero, only the second fits in one place. The checker proves that example
too. Run the following from the repository root.

```sh
python3 -m pytest tests/test_tree_profiles.py
```

## Matching the photograph at the last placement

Run these from the repository root. The larger checks take minutes and
build their tables in temporary directories.

```sh
python3 research/uncomputation/tree_clock_tools/checked/check_layers.py --nine
python3 research/uncomputation/tree_clock_tools/checked/check_photos.py
python3 -m pytest tests/test_tree_photographs.py
```

The first command includes the nine-slot check. The second checks ten
through thirteen. Use `--stock 10`, `--stock 11` or `--stock 12` on
the second command for one of the three larger tables alongside the
thirteen-slot counting proof. Both commands recheck with `coqchk`.

| Slots | First visit | Top alone |
| ---: | ---: | ---: |
| 9 | 161 | 339 |
| 10 | 140 | 295 |
| 11 | 125 | 261 |
| 12 | 116 | 241 |
| 13 | 113 | 225 |

In ten places, [two numbered plays](checked/Album.v) take 139 and 151
moves. Each has three pennies on one side and six on the other.
[Checking those orders separately](checked/PhotoRates.v) makes a
291-move finish look possible. Compare the photographs in the
[written proof](../../../monograph/tree_join.tex). Can you lift the
penny on 1? The answers differ.

[Crossing](checked/Crossing.v) cuts a real play at the last placement
on top. [Quick](checked/Quick.v) checks the initial slips and every
move between cards in both directions. [Join](checked/Join.v) checks
the price for every pair that could occur at the cut, using the same
cards for both trips. Any shortcuts introduced by grouping cards can
only make these prices lower. Separate numbered plays attain the
lower bounds. The remaining height-six distance checks were the task
T35-DIST, withdrawn on December 20; those lower bounds rest on the search.

## Nine places at height six

Two of the highs on a slip tell us enough for this case. On each side
remember the peak since the last empty board and the peak since the
last time fewer than two places were occupied. Absent entries read zero.
With nine pennies, the first peak must be at most eight on one side.
The second must be at most seven on one side. Those may be different
sides. [Prices](checked/Prices.v) checks both possibilities against
the four lower bounds in the [written proof](../../../monograph/tree_nine.tex).

[Visit](checked/Visit.v) checks the 531 moves. After the left child is
alone and the right child has been reached, all nine places are full.
Lifting the penny on 6 frees the last place. This is the penny called
2 when numbering just the right branch. To keep the top while clearing
the rest would leave only eight places for both branches together.
[NoReturn](checked/NoReturn.v) excludes that job at every length.

From the repository root, rebuild the two tables and check the kernel.
The 730,814 ordered lines give 16,187 cards and 71,035 slips. The large
Coq compilation can take several minutes and several GiB of memory.

```sh
python3 research/uncomputation/tree_clock_tools/checked/check_six.py
python3 -m pytest tests/test_nine_slots.py
```

[Six](checked/Six.v) joins the lower proof to the numbered moves.

## Matching the meeting boards in ten to twelve slots

In the [book and specification](../../../monograph/tree_routes.tex) the walk from
empty meets the reversed cleanup just below the root. Compare actual vertices
at the meeting. The outward walk has the full stock and the return has one
fewer penny available.

| Stock | Before placing the root | After placing the root | Total including the root |
| ---: | ---: | ---: | ---: |
| 10 | 471 | 529 | 1,001 |
| 11 | 382 | 400 | 783 |
| 12 | 355 | 367 | 723 |

[Both](checked/Both.v) checks the ten-slot walk and the 402-move visit.
[Eleven](checked/Eleven.v) and [Twelve](checked/Twelve.v) check every
toggle of those two clean walks. [Visits](checked/Visits.v) uses
different walks when the other pennies may stay. The first placement
on 0 is at move 369 with eleven pennies and 344 with twelve. The
clean walks first get there at moves 383 and 356 respectively.
In the shorter visits, 6 is still removable when 2 goes down.
Picking it up frees the very last penny for 0. The [steps in both
editions](../../../monograph/tree_routes.tex) use the same 77 moves
as the ten-place visit in the eleven-place case. The twelve-place
walk uses a new 76-move trip in the tree at 6. The proof checks that
no earlier prefix of either list already visits 0. Minimum visit
times need lower bounds of their own. Each file uses the same legal moves and
heap numbering as the book. The replay recompiles these modules from
source, checks their assumptions and runs the kernel over the results.
The tests compare the numbered positions with both editions and the paper.

```sh
python3 research/uncomputation/tree_clock_tools/checked/check_routes.py
python3 -m pytest tests/test_tree_routes.py
```

These witnesses prove upper bounds. Excluding faster routes rests on the
search; its kernel check (T35-DIST) was withdrawn on December 20.

## Two clocks in ten places

[The printed calculation](../../../monograph/tree_ten.tex) limits the
number of high points we have to remember to three. The fourth and later
entries are discounted to the current load. There are 2,228,485 ordered
lines on the child, 35,030 cards and 354,383 surviving slips. The
[generator](checked/large_sides.py) splits the large final table into
twelve files for the Coq parser. [Ready10](checked/Ready10.v) checks
both directions of every arrow and the initial slip. [Bills10](checked/Bills10.v)
recomputes every entry in the two printed tables.

At the final placement keep both trips to a branch on the same card.
[Fork](checked/Fork.v) certifies a way of ruling out cheap pairs without
trying every possible partner. Each question splits one necessary
condition into two cases. In each case we can keep all the offers on one
side and restrict the other side. Only the end of a case needs a sum.
There, charge the cheapest allowed trip or pair of trips on each side.
For a pair, take the two minima on a card before comparing cards.

In [Branch10](checked/Branch10.v), `Space k` means the left load is at
most k or the right uses at most 8 minus k. This saves a place for the
root. `Peak false i j` compares outward highs numbered from zero.
`Peak true i j` uses the reversed trip, with one fewer place. If one
entry is absent its side passes that test. A branch succeeds only if
both cases succeed. The two outer questions discard positions that
cannot leave one place per child and one for the root. [Short10](checked/Short10.v)
combines the resulting lower bounds with the numbered plays. The first
visit costs 402 moves and leaving only the root costs 1,001.

```sh
python3 research/uncomputation/tree_clock_tools/checked/check_ten.py
python3 -m pytest --strict-backends --require-passes tests/test_ten_slots.py
```

## One place free at the handoff

With nine places on the height-six tree, there are three different jobs.

| Requirement | Result | Proof |
| --- | --- | --- |
| Visit the root | 531 | [Six](checked/Six.v) |
| Finish the visit with at most eight down | 532 | [Spare](checked/Spare.v) |
| Never use the ninth place | Impossible | [Reserve](checked/Reserve.v) |

For the second job either the root was already reached one move earlier
or the final placement has at most seven pennies below it. In the latter
case each branch has at most six. The eight-high column now starts at
192. The numbered witness follows the 531 moves with a lift of 14.
[Handoff](checked/Handoff.v) uses these 532 moves in the right branch
of the 255-node tree. It verifies all 1,534 moves in ten places and
leaves the lower bound to the next proof. The three-node example in
that file checks the first three moves against the visit floor.

```sh
python3 research/uncomputation/tree_clock_tools/checked/check_spare.py
python3 -m pytest --strict-backends --require-passes tests/test_tree_spare.py
```

## The last full branch

The [height-seven proof](../../../monograph/tree_seven.tex) stops the film
at the last nine. [Recover](checked/Recover.v) converts any walk in a
branch to a legal play with its own heap numbering. A move at a leaf
needs no children, a move at a fork still needs both, and the free
place needed for a placement follows from the new load.

[Watch](checked/Watch.v) reads the film forwards. For each prefix it
keeps a walk on each branch, with total length no greater than the
elapsed time. The second branch can use one fewer place. If its
neighbour empties, forget the empty branch's earlier walk and exchange
the roles. The first branch has either paid the clean minimum already
or some branch still has to fill nine places. In the latter case one
of its two children can be reached from empty with seven, so it cannot
be holding its answer. This condition survives a move within eight
places. If one child empties, that empty child supplies the condition.
If a branch reaches nine, check the singleton opposite it afresh.

[Seven](checked/Seven.v) specializes the argument to height seven.
[Room7](checked/Room7.v) proves the minimum stock. The proof allows
earlier restarts, switches in either direction and either starting
side. It bounds time up to any visit, including one followed by more
work. [Budget](checked/Budget.v) uses the actual height-five floors
to show why the first branch must be allowed the parent's full stock
in the recipe. Restricting the first cleanup to eight places at height
six costs at least 620 moves overall, yet a visit takes just 531.

Rebuild all the required tables and check the complete dependency tree
from source with the following commands. The ten-place tables are large.
Allow time for both compilation and the independent kernel pass.

```sh
python3 research/uncomputation/tree_clock_tools/checked/check_seven.py
python3 -m pytest --strict-backends --require-passes tests/test_tree_seven.py
```


## Who goes first?

Run `python3 checked/check_hills.py` here with Coq 8.18. The replay
starts with the two-list fit test and compiles [Hills](checked/Hills.v)
and [Match](checked/Match.v) in fresh space before kernel checking.

List the occupancy after each move including the initial zero. At a
position on the list, record both the current load and the smallest load
from there to the end. Either number can be weakened. A higher entry is
useful as a lower bound only while its accompanying floor is respected.

* `one_walk` realizes exactly the reports forced by the two input lists.
  When the two peaks occur in different orders, the price that is forced
  is the smaller of the two sums. Taking blocks in decreasing order of
  drop attains all those requirements on one walk.
* `matching` identifies inclusion of reports with the two-finger comparison.
  `universal` gives a single interleaving below all competitors.
  `substitute` allows both input profiles to improve before merging.

[Independent tests](../../../tests/test_tree_hills.py) enumerate schedules
on short lists, including repeated zeros and ties. They compare the reports
with the turning points printed by `liu_merge`. The general proofs apply to
lists of arbitrary finite length. They do not certify the implementation
of `thr4.py` or license substituting a board with different occupied nodes.

## Computing the two thresholds from reports

From this directory, compare the two calculations.

```sh
python3 thr4.py 9 53
g++ -O2 -std=c++17 thresholds/reports.cpp -o /tmp/tree-reports
/tmp/tree-reports
```

The first calculation keeps hills and valleys and compares two lists by
moving fingers along them. The second keeps the largest high for every
surviving floor. It combines reports using the two compulsory sums in
[Hills](checked/Hills.v). The limit of 53 places suffices for this table
because an already higher peak cannot be reduced by interleaving a second
list or adding a parent. The program stops if either threshold exceeds
that limit.

Track the number kept permanently alongside the load at the end. Putting
the parent down takes one place beyond the two final counts. With the
parent kept, all lifts due at this parent can now run. They reduce the
final count to the number kept. With the parent still due for a lift,
the children must stay in place. For the two floor tests both child roots
must be available as retained results. Prune within each class only.

A failed shortcut compared those classes directly. A leaf waiting to be
lifted had the same load list and fewer permanent pennies than a retained
leaf, so it could displace a required result. The missing options give
thresholds 7 and 8 at height three where 6 and 7 suffice. The
[regression test](../../../tests/test_threshold_reports.py) repeats this
mistake in a temporary copy. The [move proof](checked/Branches.v) and
[pruning argument below](#replacement-in-the-report-table) deal with
the abstract rules. [From counts to plays and back](#from-counts-to-plays-and-back)
connects the executable Coq test to legal moves. The C++ search supplies
a separate comparison.

### Can the program put the pennies where it says?

The table of least candidate stocks gives two numbers per height. Now
we can also extract all eighteen plays.

    python3 research/uncomputation/tree_clock_tools/checked/check_tall.py

Run from the project root. To see the addresses yourself, compile
`thresholds/reports.cpp` as above and pass `--plays`. Each line gives the
height, the stock and the prefix of a play before placing the root.
The first line at each height is a visit, the second a clean finish.
Append 0 to both. On the clean line alone, append the prefix in reverse.

The generator keeps the indices of both children of each surviving
entry. Go down to their leaves, carrying the heap addresses. On the way
up, merge their actual moves by the larger drop. A branch whose root
will be lifted owes its own root first, then the lifts it inherited.
When a parent stays, do the owed lifts just after its placement.
Choose two retained roots at the top and omit final lifts until the
prefix leaves one free place. This procedure only proposes moves.
An error in the table or the merge cannot certify an illegal move.

[Tall.v](checked/Tall.v) keeps a short list of occupied addresses in
binary. Membership agrees with the original board at the start and
toggling preserves agreement at every address. The move and load tests
therefore give the hypotheses of [Fast.start_count](checked/Fast.v).
Check the final board as well, including every nonroot address on a
clean return. The kernel compares each length with its matching floor.
At heights 8 and 9 this gives 986 and 1,994 moves for visits and 1,969
and 3,985 for clean finishes. Those lengths are optimal at the stated
stocks. To certify the *first* stock, we still need the exclusions
below it.

## Replacement in the report table

Run `python3 checked/check_prune.py` for the proof in [Prune](checked/Prune.v).
It compares two ways of building tables. The first keeps every pair of
children and both choices about lifting their parent, starting with both
choices at a leaf. The second may drop expensive rows as it goes.

A row says how many pennies are down, how many will stay, and which
pairs of floor and high the load list reports. Include all weaker
reports. Two rows may trade places only when their roots agree about
staying. For a replacement to be safe, both counts must be no larger
and every report it makes must already have been made by the original.

Here are the two conditions on the program.

* A successful comparison means a safe replacement. It can miss one.
* The test against a fixed cap passes every row whose highs at floor
  zero are within that cap. It can keep extra rows.

On inserting a row, either an existing row replaces it or the newcomer
is kept and replaces any rows struck out. Every replacement can itself
be replaced because counts compare transitively, reports include all
weaker pairs and the class stays the same. Thus in any insertion order
every row passing the cap test has a survivor at least as good.

Why is this still true if we prune the *previous* tables as well?
Fix a parent row from the full table that fits the cap. Each child
fits too. Every child high at floor zero survives merging and putting
down the parent, even if many lifts follow. By induction replace both
children with survivors. Their combined reports are a subset of the
original ones. Each single report is inherited, and for a paired report
we can use the same two witnesses in the old rows. The peak on placing
the parent is smaller or equal since it is one plus the two present
counts. Make the same choice about keeping the parent. If kept, both
new counts are one plus the two retained counts. Otherwise the present
count is the peak at placement and the retained count is the sum of
the retained counts. Each can only decrease. The surviving floors
therefore only decrease, and the new high at each is the larger of the
previous high there and the placement peak. The replacement still fits
the cap. Apply the insertion argument once more. Conversely, induction
shows every surviving row was in the full calculation.

For a visit, both child roots must stay, the merged peak must fit and
the final counts must leave space to put down the parent. For the clean
test reserve one more place throughout the merge. Replacing either
child preserves all these tests. Hence up to the cap both calculations
give exactly the same decisions. This is a theorem about the tables.
It leaves open the equivalence between those tables and all the needed
tree plays, and whether the concrete arrays implement each rule.

## Checking the finite table in the proof assistant

Run `python3 checked/check_corners.py` here. This regenerates the
calculation inside Coq and runs the kernel checker from a clean
directory. The Python wrapper supplies no table values.

Think of a report (i, u) as a corner of a rectangle. Fill in every
integer pair from (0, 0) to (i, u), edges included. For example, (2, 8)
covers (1, 7) but misses (1, 9). A row remembers a list of corners and
the two counts we had before. It represents the union of the rectangles.

* **Can we leave out this corner?** A corner belongs to the union
  precisely when a listed corner reaches at least as far in both
  directions. If so its entire rectangle belongs. Consequently, testing
  all listed corners tests inclusion of whole unions. On insertion
  ignore a covered corner. Otherwise insert it and erase any it covers.
  Each step preserves the union, even with repeated corners in arbitrary
  order. For rows require agreement on retention and compare both
  counts as well. A row fits a cap exactly when no listed height exceeds
  it, since every listed height occurs at floor zero.
* **Why can we work on just the corners?** Keep the reports of each
  child and, for every pair (i, u) and (j, v), include the corner
  (i + j, min(u + j, i + v)). Every coordinate in this rule can only
  increase when we replace a point by a covering corner. So we cover
  all the demands that weaker points could have made. Conversely every
  generated corner is itself a compulsory demand. If the parent ends
  with e down, replace each floor i by min(i, e) and include (e, t)
  where t is the count at placement. This clips the union at e and
  adds the whole new rectangle, exactly the rule for placing the parent
  and making the lifts due. [Corners.v](checked/Corners.v) checks
  the two implications for these operations.
* **Why can we use this at every level?** A leaf makes just the corner
  (1, 1), once for each retention choice. If every remaining row
  represents a full-table row, the corner rule just proved gives the
  same fact for each newly generated parent. Conversely take a
  full-table row within the cap. Each child fits because its high at
  zero survives the parent. Using representatives at least as good
  for both children preserves the parent's retention class and cannot
  increase its two counts or reports. Its representative survives
  screening. Each deletion during insertion leaves a replacement at
  least as good. These comparisons are transitive. Thus a representative
  remains, completing induction. The same comparisons preserve both
  final tests. [Packed.decides](checked/Packed.v) proves this for the
  executable calculation, keeping the full table as the specification.

For height h, use the child table at h − 1. Test both child roots kept,
enough room for the parent at placement, and enough room for the merger
with zero or one place reserved throughout. For each proposed minimum r,
check success with r and failure with r − 1. A pair passing with any
smaller supply also passes with r − 1, so these two checks suffice.
Both calls use the same cap, at least as large as the greater proposed
minimum. The symbolic minima in [Totals.v](checked/Totals.v) are

| Height | Visit | Clean |
| ---: | ---: | ---: |
| 1 | 3 | 3 |
| 2 | 4 | 5 |
| 3 | 6 | 7 |
| 4 | 8 | 9 |
| 5 | 13 | 13 |
| 6 | 18 | 19 |
| 7 | 26 | 27 |

Totals proves these minima for the full symbolic recurrence in Prune.v.
Least transfers any such pair within the tree size to the numbered game.
The C++ implementation remains outside the Coq proof.

## Bringing a lift forward

This step of T35-ROOM is in review. Run `python3 checked/check_early.py`
for the [proof](checked/Early.v) against the original `legal` predicate.
In a play starting empty with at most two toggles of each node, the first
toggle places it and the second lifts it. Record the order of placements
and the occupied spots at the end.

Suppose we can put our finger on a held penny and see a lift of it coming
up. No move in between changes that penny or uses it as a child. Can we
lift it now?

Every child of this penny had to be there at its placement and must
be there for the lift. A child couldn't disappear in between and then
return. That would require placing the child twice. So the lift is
legal now. Perform it. Until the old lift, we have the same board as
before with just this one penny missing. All the intervening moves
are still legal, and a placement has at least as much space. Skip the
old lift. We are back on the original board.

Count how many moves follow each placement and add those counts.
Bringing the lift forward decreases this number by one for every
placement it passes. If it passes any placement, make the exchange.
There are finitely many pairs of cuts to check and the number cannot
decrease forever. [Early.normalize](checked/Early.v) therefore gives
a legal play of the same length and final board, with the same placements
in order, in which no such lift can pass a placement.

For a lifted child with a unique parent that was touched, the parent's
last toggle precedes the lift. Any later toggle would require a child
that can never come back. Immediately after that last toggle the child
is still there. Until the lift nothing can use it. By normalization
there are only lifts in between. This is `Early.by_parent`. On a tree
whose root stays, follow these parents up to the first retained one.
The pending lifts in that chain belong to the same gap after its
placement, in parent-before-child order.

Try the heap numbered 0 through 6. Toggle 3, 4, 1, 3, 5, 6, 2, 0, 3, 1.
The second placement of 3 makes the last lift possible. Bring that lift
forward across the replacement of 3 and it fails. The
[tests](../../../tests/test_tree_early.py) include this boundary and
the place-once finishes with the root kept on seven nodes. The formal
proof still needs to be joined to the parent recursion and the retained
count comparison in both printed editions.

## What survives placing a parent?

[Finish.v](checked/Finish.v) proves the following arithmetic under the
stated handoff rules. Run `python3 checked/check_early.py` to check it
along with the early-lift proof and the count on the actual board below.

Say we had five pennies down between the two branches. We put a sixth
on their parent and lift three, leaving three. Take an earlier promise
that at some moment we reached eight and from then on never dipped below
four. The eight happened. The promise about four is now false. A promise
about three survives. And even if we had never reached six before, we
can now promise six with a floor of three.

In general append a stretch beginning at its highest load H and ending
at its lowest load E. A report (i,u) says we reached at least u and
from there onward kept at least i down. It holds on the longer list
exactly when i is at most E and either u is at most H or the report
already held on the old list. Every floor has to last through the end.
If u exceeds H the witness has to be on the old list. Conversely, the
first instant of the added stretch witnesses every allowed u up to H,
and every old witness with floor at most E survives. This includes
the case H = E with no lifts.

Take the one schedule from the two-list theorem. The same schedule works
for every such ending. If we replace both child lists by ones whose
reports are subsets of the old reports, every compulsory report still
comes from the old pair. Provided H and E do not increase, each report
of the new schedule with its ending therefore holds on **every** old
interleaving with its ending. This is `parent_mono`.

For each child count how many pennies are down and how many will stay.
The difference counts pending lifts. We have two cases.

* If we keep the parent, it adds one to the sum of the two staying
  counts. When all pending lifts are done that sum plus one is E.
* If we still have to lift the parent, it adds one to the sum of the
  two present counts, giving H. With no lifts yet, E equals H, and
  the parent itself is among the pennies still due.

In both cases H is the sum of the two present counts plus one. Reducing
either child's two counts within its class cannot increase either new
count or H. A kept parent has no pending lift left in its subtree.
A parent due for a lift has at least one. These are `counts` and
`replace_counts`. The
link to actual plays goes as follows.

## Which pennies are still on the board?

Stop the film just before a penny goes down. Fast forward through
that placement and any lifts, stopping just before the next penny
goes down or at the end. Call these the two cuts. Use the order of
lifts from [the earlier argument](#bringing-a-lift-forward). Each
node can be placed at most once, and the root stays to the end.

Try 3, 4, 1, 5, 6, 2, 0, 3 on the seven-node tree. At the second
cut for 1 we still have 3, 4 and 1. We finish with 4 and 1 on that
branch. Where did the calculation go wrong? We waited to lift 3.
Bring the lift forward to just after placing 1. Now the branch at
the second cut looks exactly as it will at the finish.

Here is the rule that makes this work. At either cut pick any child
already touched. It has a lift coming exactly when both of these hold.

* The child will be absent at the finish.
* Its parent still has a move to make.

If a lift is coming, it is the second and last touch. Suppose the
parent has no move left. From this cut to the lift nothing can use
the child. Only its parent could. So we could bring the lift forward
across the next placement, contrary to the chosen order. Conversely
the parent needs the child for its coming move. The child has already
been placed once and cannot come back. It must still be down. If it
will be absent at the finish we owe a lift. This is
[Pending.next_lift](checked/Pending.v).

The new penny is still there at the second cut. The root stays by
assumption. For every other node its parent must be used to reach
the root. That parent couldn't have been placed before this penny
and we have stopped before the next placement.

Now every descendant was placed by the first cut. At the second cut
there are two possibilities.

* If the new penny stays, it has no more moves. The rule above says
  that no child has a lift coming. Repeat down the tree. The entire
  subtree is now on its final board.
* If the new penny will be lifted, it has a move coming at both cuts.
  So for each child the rule gives the same answer twice. Repeat
  down the tree. Every descendant has exactly the same status at
  the two cuts. A descendant awaiting a lift is still there. Any
  other descendant is already in its final state.

Count the places on the two branches separately. In the first case
we end the stretch with the two final counts plus one. In the second
we end it with the two original counts plus one. Immediately after
the placement we always have those original counts plus one.
[Pending.heap_handoff](checked/Pending.v) proves these equations
directly with the original move rules and the two entries of
[Finish.after](checked/Finish.v). Count each site once in its own
branch. The [test](../../../tests/test_tree_early.py) follows every
placement in the normalized seven-node examples and the delayed
lift above.

## Can I actually lift them?

Take the left branch with 1, 3 and 4 all down and all due to be
lifted. Start with 4 and we lose a child of 1. Start with 1 and we
can take all three. The penny at 0 can stay where it is.

More generally pick any collection of whole subtrees, all of whose
nodes have been placed in a legal play with at most one placement
per node. Save the board at this cut and the board at the finish.
We want to restore the selected part to its final condition. We
can even start with different pennies outside it.

Every selected node absent at the cut has already been lifted.
Every selected penny due to come off has its children present at
the cut. They were required at its placement and will be required
again at its lift. They cannot be placed twice. This is the earlier
argument in [Early.before](checked/Early.v). We still have those
children on the changed board because we picked whole subtrees.

Go through the heap numbers in increasing order. Lift just the
selected pennies present now and absent at the finish. Every child
has a larger number than its parent, so none of the required children
has gone missing. Each move returns a penny. No outside spot changes.
This proves [Repay.repay](checked/Repay.v). It also works without
normalizing the order first. Lifting a penny now may prevent a
future use by its parent, so this construction is for the point
where we have finished using the selected results. It need not
preserve an arbitrary continuation of the old play.

Run `python3 checked/check_early.py` to replay both steps. The
[tests](../../../tests/test_tree_early.py) vary all four outside
spots in the example. Still needed are the full decomposition of a
play into two histories, construction of a play from their chosen
schedule, the pruning proof, the numerical thresholds and the
complete argument in both editions.

## How short can the slip be?

Run `python3 checked/check_ranks.py` for a fresh build and kernel check.
The [printed argument](../../../monograph/tree_ranks.tex) uses one-based
finger positions. The Coq files use index zero for the first high.

For two independent jobs give the longer final load list of highs to
the left. Let the loads at the end be n and m with n ≥ m > 0. Each
walk starts at zero, moves by one at each step and fits separately
in s places. Assume n + m ≤ s. Test just the first k highs on both
lists for 0 ≤ k ≤ s, or all of them on a shorter list.

* [Climb](checked/Climb.v) links the peaks read from actual moves to
  the interleaving relation. A test that always works requires k ≥ n.
* [Shortage](checked/Shortage.v) shows that for k < n any pair passing
  the test fits with at most min(m,n−k) extra places.
* [Twin](checked/Twin.v) constructs two inputs agreeing on both
  lengths, final loads and reported highs. One fits and the other
  requires that many extra places, so inventing a different decision
  rule on just those observations cannot fix the problem.

The proposed guess that one extra place would always suffice failed.
At s = 6, n = m = 3 and k = 1 the hard pair reaches six and five,
respectively, and keeps three apiece. The last high needs at least
eight places. Giving the first job a dip to one lets the second finish
while it waits. Two harmless excursions at the start of the hard
version equalize the lengths. The [tests](../../../tests/test_tree_ranks.py)
evaluate the moves by interleaving directly, including repeated visits
to zero. This is a worst case for load lists. More restrictions may
apply on a particular tree.

[Ranks](checked/Ranks.v) handles a different operation. Once all later
highs have been lowered to the final count, clipping the first k highs
above s−k preserves the discounted test exactly. The greatest partner
is itself a valid decreasing word. Applying the operation twice recovers
the original word. [Pairs](checked/Pairs.v) shows how to use this for
prices. Both tickets belong to one marked card before pairing. Check
the return against s−1 places. A substitute from another card must
carry its own pair, the same count and both clipped words. Given that
each omitted pair has such a retained pair at no greater cost, a lower
bound on the retained pairs covers all pairs. The visit component of
`compressed_meet` is deliberately zero. Only the clean bill is at issue.

[peak_prices.py](checked/peak_prices.py) computes the small tables for
widths up to four. For each inward and outward allowance, decreasing
one positive entry by one while preserving order gives a predecessor.
Every smaller word is reached by such steps, decreasing entries from
right to left until each reaches its target. Process words by increasing
sum to propagate the cheapest offers, first over the outbound allowance
and then over the return allowance. Each cell now contains the minimum
for all pairs below both allowances. The tests compare the result with
all combinations of four tickets on small tables. The proof of the
general comparison is independent of this implementation. A proposed
numerical minimum still needs a lower certificate against legal moves
and an actual matching walk.

## Eleven and twelve places at height six

The eleven-place proof has passed the recursive kernel check. The
[lower bound](../../../monograph/tree_eleven.tex) appears in both editions. Twelve places rests on the
search: its kernel check (T35-DIST) was withdrawn on December 20. The commands start in empty temporary directories. They can
take hours and use many gigabytes of memory. Use one at a time.

```sh
python3 checked/check_eleven.py
python3 checked/check_twelve.py
```

Both check the original heap rules in 127 places on the tree, with
no paid erasures. In the eleven-penny case, keep the separate arrival
prices with eleven down to four pennies through height four. At five
keep eleven through seven. Retain three highs on the discounted slips.

In twelve places retain the columns down to four and seven again.
[Two extra arrival questions](checked/twelve_slots.py) keep apart
some boards these columns alone would mix.

1. At height four allow a head start with at most one penny already
   down on any line reachable with twelve. Give each such line price
   zero and take distances with ten.
2. At height five start with nine and return three pennies all at once
   while at most three are down. Take the nine-place arrival prices at
   those possible handoffs as starting prices. Propagate them with six.
   The priority queue handles sources that start at different prices.

Use these answers to separate cards. The player never has to take the
head start or return three pennies. Passing to cards still carries
every permitted step to an edge. Retain four highs. The generator
splits the sheet under its first four levels into sixteen subtrees,
then checks that putting them back together recovers the entire sheet.

Here are the arithmetic checks on the candidate tables. The smaller
count n is measured just before placing the top. It is positive and at
most half the available space after reserving a place for the top.
For each n use every other count from n through supply minus one minus
n. Match trips on one card, compare their clipped words as above and add
one for the parent. The entries include that one.

| Supply | Ordered lines at five | Cards | Slips | n=1 | n=2 | n=3 | n=4 | n=5 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 11 | 5,417,821 | 66,543 | 1,001,817 | 871 | 787 | 783 | 787 | 795 |
| 12 | 17,614,861 | 111,788 | 3,987,054 | 777 | 727 | 723 | 723 | 723 |

A low bill need not describe a legal walk. For example, the value
723 occurs for three different smaller counts. The [checked twelve-place
walk](checked/Twelve.v) has three down on one branch and eight on
the other. Count both trips and it uses 304 moves on the left and
418 on the right. The eleven-place walk has seven down and three,
using 352 and 430 moves. The [move tests](../../../tests/test_wide_tree_cards.py)
check each toggle. These walks make no claim about how quickly other
splits can be realized.

For eleven pennies the smallest entry is 783, attained with three
down on the smaller branch. Any clean play gives two trips on each side
to the same board, by cutting at the last placement of the top and
reading the rest backwards. Remove any earlier moves on that top.
The outward trips share eleven places and the reversed trips share
ten. Passing to cards and discounting the later highs only relaxes
these requirements. The pair calculation therefore charges at most
the time taken by the original play. Its minimum bounds every clean
play from below. In the exhibited walk the seven-penny side takes
173 moves out and 179 on the reverse trip. The three-penny side takes
209 and 221. The first three highs shortened as above are 3,1,1 on
both trips for the first side and 2,2,0 on both trips for the other.
The opposite allowance for 3,1,1 is 2,2,0. The actual moves total
173 + 179 + 209 + 221 + 1 = 783. The lower check uses only the
minimum needed for the theorem, so it need not assume that every
other discounted table entry can be played.

The lower proofs use a second calculation. [Fork](checked/Fork.v)
checks a tree of alternatives on the full tickets. At a question about
highs, the two-finger inequality forces at least one of two restrictions
on the left or the right. At a question about space, a lower limit
on one count forces an upper limit on the other. Carry both trips
together down every possible branch. At a leaf even the cheapest
remaining pair on each side must suffice for the proposed lower bound.
[Time11](checked/Time11.v) and [Final12](checked/Final12.v) connect
this check and the exhibited plays via the last placement of the root.
The lower proofs do not rely on trusting Python's word comparisons.
The eleven-place visit component only tests a lower bound of 339.
The twelve-place visit component is zero. Neither is an exact visit
claim.

### Can either first visit be cheaper?

The [search](visit_search.cpp) works on these two supplies only.
The two Coq plays show the times are attainable. Coq also checks
the final comparisons for the lower bounds. Three premises about
the branches rest on the search; their kernel check (T35-DIST) was withdrawn on December 20. Rebuild the graphs and run the search with

```sh
python3 visit_search.py 11
python3 visit_search.py 12
```

Run one at a time from this directory. Generating the twelve-place
graph alone takes several gigabytes. The [driver](visit_search.py)
writes the same child grids as the clean calculation, with four
unsigned 32-bit integers per entry. The final graph retains every
projected move. We can always follow a real play on it. Following
its arrows backwards to a real play can fail, because an arrow
out of a card might start at a different board.

Here is how the two searches meet.

1. Stop just before the first placement on 0. Each branch ends
   with its top down. Each has visited all 63 places, by following
   the prerequisites down to the leaves. If it ends with n pennies,
   it has taken at least 126 − n moves. At least one place is needed
   for the other top and one more for 0. Subtract those from the
   stock to bound n. This gives a safe stopping time on the other
   branch, even in the test where we ask for one move too many.
2. Walk the graph from empty in increasing time. Keep *every* high
   on the slip. High i is the largest load since the last time we
   had fewer than i down. On a lift drop the last high. On a
   placement bring each high up to at least the new load, recording
   that load as the last high. On the same card we may ignore a
   later slip with every high at least as large. Both updates preserve
   this comparison and both slips can follow the same graph arrows.
3. Once the branch top is down we can compare across cards. A cheaper
   slip with fewer entries and no higher entries might replace the
   real one in our list. It follows that every successful pair must
   have a pair of offers no dearer, no longer and no higher.
   This is only a necessary condition. Try **every** actual pair of
   final counts at least as large as the offer lengths, with room left
   for 0. In particular do not insist that the cheaper slip tells us
   how many pennies the real walk leaves behind.
4. If high i on the first branch plus j exceeds the stock, then high j
   on the other branch plus i must fit. Otherwise consider the two last
   rises to i and j. The later branch has to perform its entire remaining
   trip beside at least the earlier count. Its high breaks the budget.
   Apply this test to each offer to get upper limits on its partner.
   Each resulting list of limits is nonincreasing.
5. For a given list of limits and an actual final count, find how
   cheaply a **real** branch can finish. Suppose the limit drops
   after position i. Change to the lower supply at a time with at most
   i pennies down. If a play meets the limits, the last time it had
   at most i down is such a time. These times come in order. That
   instant fits the lower supply too, since even the lowest limit is
   at least the final count. Conversely, if a change is possible,
   every high beyond i occurs after the change. Several changes may
   happen together.
6. Start at the empty card on the first supply. Compute distances
   for card and supply together, giving the changes cost zero and
   each ordinary move cost one. Now start at the **other end** on
   the tree itself. Enumerate every finishing board with the top down
   and the specified count, up to swapping children. Undo legal moves
   and supply changes. A move is its own inverse when the children are
   present. Drop a search branch if the projected distance exceeds the
   time left. A real prefix would have given a card path within that
   time. An absent grid entry likewise rules out a reachable prefix.
   Reaching empty early is allowed since we ask about an upper limit
   on time. Every remaining change of supply can be undone at empty.
7. Two subtrees have the same code exactly when the root bits agree
   and the two sorted child codes agree. At leaves the bit alone
   suffices. This proves the child-swap test by induction. Each code
   has one bit per position, so even the last fits in 63 bits. Equal
   children need only one choice of side for the next move. Cache
   the greatest time allowance tried on a board at a given supply
   stage. Returning there with less time cannot help. A cycle back
   to an unfinished search can be removed. Test time allowances in
   twos since the parity of the length equals that of the load on
   every card path and every real path.
8. Add the two prices and one for 0. We can stop a branch search
   as soon as even its cheapest remaining possibility rules out a
   saving. If a pair still looks cheap and two limits conflict at i
   and j, split into two searches. In one reduce the first limit to
   stock minus j at i and lower all later limits as needed. In the
   other do the corresponding thing at j. Step 4 guarantees coverage,
   and each split strictly reduces the sum of the limits. If we
   cannot exclude a pair, report it. A surviving pair still needs
   a walk.

The [supply theorem](checked/Supply.v) proves step 5 starting at any
load no larger than the first threshold. It allows a whole list of
changes on one board. It also proves coverage of both arms in step 8
for every actual interleaving. If any later high violates the reduced
limit, the same suffix witnesses a violation at the earlier threshold.
Run `python3 checked/check_supply.py` to check these statements.

| Pennies | Offers | Pairs | Choices of actual counts | Lists of limits queried | Extra splits | Proposed floor |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 11 | 606 | 509 | 1,533 | 84 | 0 | 369 |
| 12 | 1,910 | 54 | 54 | 72 | 14 | 344 |

Both searches refuse a floor one higher. With eleven, 186 and 182
survive the second test. With twelve, 147 and 196 survive it.
Include one move for the top. That second split differs from the
159 and 184 on the actual twelve-place slip. The distinction matters.
A failed exclusion alone would give us no construction.

### What the final comparisons prove

Run `python3 checked/check_supply.py` to rebuild the proofs and
recheck them with coqchk. [VisitCut.v](checked/VisitCut.v) splits a
numbered play just before the first move on the root. An occupied
63-node branch holding n pennies already took at least 126 − n moves.
That leaves at most 251 moves on either branch of a putative play
under 369 with eleven pennies, or 227 under 344 with twelve.

[VisitPairs.v](checked/VisitPairs.v) checks every pair of offers
including equal partners, every possible pair of actual final counts,
and both ways of resolving a conflict. A limit on the search for a
split cannot certify a price. At the limit the price still has to
suffice. [The input reader](checked/visit_tables.py) expands the
lowest hex digit first. The two files contain 606 and 1,910 offers
and 84 and 72 prices respectively. The C++ drivers must reproduce
those rows exactly. The Coq proofs compute the comparisons again
from the rows.

[VisitBranch.first11 and first12](checked/VisitBranch.v) require
three facts for each stock size.

1. The graph represents every legal step starting with the empty branch.
2. The drawers pass the local check, quoting every possible finish
   with room for the other branch root and the last move.
3. Each listed price is a lower bound on every branch walk meeting
   its limits, finishing load and time cutoff.

There is a second way to do this comparison. Give both branches
the whole stock to begin with. Stop just before the first root move.
If the branches then hold n and m pennies, both numbers are positive
and n+m is less than the stock. Exchange the branches if necessary
to put n first. There are 25 possible pairs with eleven pennies and
30 with twelve. A branch ending with n pennies costs at least 126−n
moves. Each of its 63 nodes had to be filled, and all but n had to
be emptied at least once.

Whenever two of the proposed allowances cannot coexist, try both
possible restrictions. [FullSupply.direct](checked/VisitBranch.v)
proves that every play goes down at least one of these paths.
Each split keeps both time bounds. Running out of splits before the
prices suffice makes the check fail. The two comparisons below trade
the drawer premise for many more individual prices.

| Stock | Final pairs | Splits in search | Required prices | First visit floor if all prices hold |
| ---: | ---: | ---: | ---: | ---: |
| 11 | 25 | 286 | [285](checked/full11.txt) | 369 |
| 12 | 30 | 721 | [751](checked/full12.txt) | 344 |

Run these from the tree_clock_tools directory.

```sh
python3 visit_search.py 11 --full-supply
python3 visit_search.py 12 --full-supply
python3 checked/check_supply.py
```

The first two commands regenerate and compare the price lists.
The third constructs the comparisons in Coq, checks the two
conditional bounds on numbered moves and tests that raising either
target by one fails. The eleven-place search counts 60 lookups without
a grid address across two sweeps of candidate finishes. These are
lookups, possibly repeating the same shape. Only the finish enumeration
allows this. [Endpoints.listed_reachable](checked/FinishCards.v)
proves that a valid index gives every reachable board an address.
The price proofs still have to supply that index and check the
addressed finishes. Neither a successful search nor a conditional
comparison by itself establishes the visit floor.

[CheckedPrices.priced11 and priced12](checked/CheckedPrices.v)
reduce the third premise to local inequalities on a potential for
each ticket. Coq checks the ordering of all 84 and 72 lists and
compresses consecutive equal limits. The first limit stays even
when it equals the whole stock. A walk can leave the empty board
and come back before its last climb. A separate initial stage lets
that prefix run at full stock before taking the first limit at
load zero. The price starts at zero there. Telescoping the checks
along the walk bounds the quoted price by its length.

### When one price per card is too weak

On the three-site tree a lone leaf costs one move and the lone root
costs five. If a table remembers only how many places are occupied,
both have the same address. Raising the price at that address to five
would immediately give the wrong answer for the leaf.

[BoardPrice.route](checked/Raised.v) takes the larger of two lower
bounds, one at the card and one at the actual board. The second may
vary even at the same address. It has to meet the following tests.

* At each stage the combined price must agree under child exchanges.
  For a positive correction choose a representative and check every
  legal incoming move. Its predecessor's combined price plus one must
  cover the correction. The graph check already covers the base price.
* When a supply limit changes, the price on the new side cannot exceed
  the old price at the same board. This step has no move to pay with.
* Start at zero. Check the advertised price at every ordered finish of
  the requested size. The proof moves these tests to arbitrary finishes
  by swapping whole branches. It allows preparation to return to empty.

The three-site control gives every count card every possible exit and
charges just one move for a nonempty card. The board correction recovers
five for the lone root. Increasing that price to six violates the two
incoming inequalities.

[GridCodeProof.combine](checked/GridCode.v) reads one card at each fork
using the ordered grids already supplied to the clock check. It checks
the same join inequalities and yields both an explicit function and
the earlier representation theorem. [Encoder.to_board](checked/IndexCards.v)
uses a binary check on card indices and proves that exchanging children
preserves reachability, including when the exchanged play starts on
a different side. The eleven- and twelve-place scripts request the
indexed result and the range certificate from each generated table.
The quick supply replay also tries a grid missing the leaf exits and a
table whose last index is excluded. Both tests must fail on these inputs.

The C++ replay reconstructs the child grids, checks the local drawers,
and counts distinct sorted finishes against an independent shape count.
For prices it checks every projected edge and supply change, then
checks the incoming moves at every board where the backward search
needs a stronger bound. It includes moves skipped by symmetry in the
search. The two runs gave the following counts.

| Stock | Strengthened tables | Raised boards | Incoming moves |
| ---: | ---: | ---: | ---: |
| 11 | 66 | 313,667 | 5,576,953 |
| 12 | 40 | 184 | 4,076 |

[Distances.v](checked/Distances.v) proves why checking the stronger
bound only at raised destinations suffices. [BoardSwap.v](checked/BoardSwap.v)
handles child order. The two graph replays supply the indexed joins. The drawer contents,
the price tables and the remaining
address and price premises below still need numerical kernel checks. BoardPrice.eleven and BoardPrice.twelve
are conditional on those inputs. The C++ run
is a search, not a kernel proof; the kernel check (T35-DIST) was withdrawn on December 20.

### Which board corrections can stand alone?

The card under a board is its address in the projected graph. A
correction on the actual board may exceed the price at that address.
For twelve places, [the extracted data](checked/raises12.txt) give the
corrections and the graph's local answers, before any correction.
The first column distinguishes those two kinds of records. The next
three give the limit list (hexadecimal, first limit at the right),
the number of changes still possible and the heap bits (hexadecimal,
root in the low bit). A lift record ends with the proposed price.
A base record ends with the address and its distance.

[LocalCosts.verify](checked/LocalRaises.v) reconstructs both branches
at every fork, both possible exchanges, every legal toggle and each
applicable free change in supply. On a move into a board priced at d,
its predecessor needs at least d−1. On a free change it needs d.
If the correction on the predecessor suffices, stop there. Otherwise
send the exact board, stage and required lower bound to the graph.
The initial zero-load change in CheckedPrices remains in this calculation.

The [generated proof](checked/local_raises.py) counts 14 schedules that
need no base prices to check the sparse condition. This still assumes
that child exchanges preserve the addresses, as implied by the
[swapped entry test](checked/SwapCode.v). The other 26 schedules
leave 3,106 requests, counting repeats. Twenty leave 32 apiece and
six leave 411 apiece. The remaining 976 comparisons among the 4,076
ordinary moves and six supply changes are covered by the corrections.
For every one of those 26 lists the kernel refuses setting the first
price to zero and refuses dropping it. The test for a missing price
does not apply to the 14 empty lists.

A list that passes proves the inequalities **conditional on**
Receipts.accurate. For each remaining request that means the exact
computed board must have the quoted address, and the projected
price at that stage and address must cover the quoted lower bound.
The proof does not assume that the distance search found shortest paths.
The graph checks, initial and finishing tests are separate obligations.

Run `python3 checked/check_supply.py` here for the kernel replay.
To regenerate the local data in an empty temporary directory use

```sh
d=$(mktemp -d)
python3 -c 'from visit_search import write_cards
import sys
with open(sys.argv[1],"wb") as out: write_cards(out,12)' "$d/cards"
sha256sum "$d/cards"
c++ -O3 -std=c++17 -Wall -Wextra -Werror checked/raised_rows.cpp -o "$d/export"
"$d/export" 12 checked/visit12.txt < "$d/cards" > "$d/rows"
cmp checked/raises12.txt "$d/rows"
```

### Which eleven-place prices still need the graph?

For eleven places there are 313,667 corrections across 66 supply
schedules. For each incoming move, first check the price at its
predecessor among the corrections. Looking through the whole list
for each predecessor is expensive. [Bucket.value](checked/IndexedRaises.v)
puts boards with the same key into one list. Exchanging children
preserves the key. The full equivalence test still decides whether a
board in the list applies, so a collision cannot grant a higher price.
Bucket.same proves equality of the ordered requests with the full scan.

The export includes 5,576,953 incoming moves and 101 possible
changes of supply. After using the corrections, 1,073,693 requests
remain. Consecutive identical pairs of address and price fit into
119,872 runs. [The decoder](checked/BinaryRaises.v) uses binary
naturals to read all 63 positions and expand the runs. For each
schedule Coq checks that the resulting list covers the ordered costs,
including repetitions. To reproduce it, use the same export program
as above, in the tree_clock_tools directory.

```sh
python3 -c 'from visit_search import write_cards
import sys
with open(sys.argv[1],"wb") as out: write_cards(out,11)' "$d/cards11"
"$d/export" 11 checked/visit11.txt < "$d/cards11" > "$d/rows11"
python3 checked/check_eleven_raises.py "$d/rows11"
```

[The replay](checked/check_eleven_raises.py) checks the export digest,
recomputes which requests to send, compiles all schedules and checks
the proofs again with coqchk. The digest identifies the input.
### Checking each address and price separately

A quote can be large enough at the wrong address. To find that error
[Address.checked](checked/Address.v) reads the actual board of each
request through the ordered grid. It compares the binary result with
the quoted address before using the price at that stage. A missing
entry, extra quote or short list fails. For example, interchanging
two equally priced cards still pays all the local bills. The
[negative test](checked/RejectAddress.v) rejects that interchange.

[Address12](checked/Address12.v) proves symmetry on each level of the
actual grid and checks all 3,106 twelve-place addresses. Its conclusion
requires the price comparison alone for each of the 40 correction lists.
[Address11](checked/Address11.v) gives the corresponding implication for
the indexed requests. The large replay generates a proof for each of
the 66 lists and checks them together in Locations11. The full
eleven-place run passed coqc and coqchk, including all 1,073,693
requests. This settles the address equalities under child swaps.
Each price comparison still needs the labels at those addresses.
Run the first
two commands below to check the prices independently from the C++
search. The last two rebuild the much larger kernel checks, one stock
at a time. Use the exports above, keeping the temporary directory.

```sh
python3 checked/price_rows.py 11 "$d/cards11" "$d/rows11"
python3 checked/price_rows.py 12 "$d/cards" checked/raises12.txt
python3 checked/finish_rows.py 11 "$d/cards11" "$d/rows11"
python3 checked/finish_rows.py 12 "$d/cards" checked/raises12.txt
python3 checked/check_addresses.py
python3 checked/check_addresses.py --eleven "$d/rows11"
```

For a selected eleven-place price table append `--price D999` to
the final command. That requests the graph inequalities, ordered
price comparisons and both endpoints for the schedule 9, 9, 9.
Its requested lower bound is the **price** row 197 in
[the menu](checked/visit11.txt). The **offer** row 185 for the
same schedule is a separate entry. Running without this option
checks the addresses only.

To check several individual branch bounds against the original
menus, use the following commands. They include schedules with and
without corrections. They are expensive and should run separately.

```sh
python3 checked/check_addresses.py --price12 D69aaa --price12 D7aaaa --price12 D6aaaa
python3 checked/check_addresses.py --eleven "$d/rows11" --price D7bbb --price D999
```

The requested prices in command order are 177, 173, 175, 172 and 197.
[The generator](checked/price_rows.py) shares equal parts of the
binary price tables. Each generated `walk_bound` takes the checked
price back to a legal branch walk from the empty board, through
[the encoder](checked/IndexCards.v). Each applies only at the stated
final count and under the stated supply limits.

How do these separate results fit into the lower bound?
[The aggregation proof](checked/check_addresses.py) goes through
the **price** list in order. For a selected row Coq requires a proof
of its actual walk bound, including the count, order of supply changes
and time. For every other row it keeps exactly that price as a premise.
The result is an implication from the outstanding list to
`VisitBranch.lower` on the original list. For example, checking 999
and 7bbb leaves 82 of the 84 rows for eleven places. Changing the
outstanding 195 for 99a to 194 makes the proof fail. The 185 offered
for 999 cannot stand in for the price of 197 either.

To request every price, replace the individual selections by
`--all-prices`. Keep `--eleven "$d/rows11"` for eleven places and
omit it for twelve. The full replay requires a separate proof for
each stock. Only with an empty outstanding list does the generator
also ask Coq to prove the unconditional menu bound. This is a large
computation. The graph and drawer premises of `VisitBranch.first11`
and `VisitBranch.first12` are still separate.

How many prices require separate proofs? Take the eleven-place requests
D5999 and D6999. Both require at least 196 ticks when four places
remain occupied. The second permits one more occupied place at the
fourth level. A lower bound that holds even with this extra freedom also
holds under the tighter limit. A bound at a different final load would
say nothing here.

[PriceOrder](checked/PriceOrder.v) checks this implication for every
request in both tables. It also proves that no smaller selection from
each table covers that table by this comparison alone. A different proof
could still need fewer requests.

| Route | Eleven places | Twelve places |
|---|---:|---:|
| Using drawers | 56 of 84 | 66 of 72 |
| Full supply | 268 of 285 | 603 of 751 |

Run `python3 checked/check_addresses.py --check-order` to rebuild all four
comparisons, check the lists selected by Python against Coq and recheck
the proofs with coqchk. This proves the reductions with the remaining
prices as premises. To prove the prices on the drawer route, use
`--ordered-prices` in place of `--all-prices`. Both ask for exactly
the original joint bound. The graph and drawer checks are still required.

The full-supply route for twelve places needs no drawer check.
[check_full_prices.py](checked/check_full_prices.py) builds the sides
graph and its address proof, extracts the corrections for
[full12.txt](checked/full12.txt) with
[raised_rows.cpp](checked/raised_rows.cpp) (124 tables, 17,041 raised
boards, 337,180 incoming moves) and checks them in one Coq module. It then
proves the 603 selected prices, each bound to its printed ticket, and
assembles them into `first_visit12`: every legal first visit to the root
of the height-six tree with twelve places takes at least 344 moves. The
last step is `MenuCut.direct12_all` and `Load12.minimum`, then coqchk.
The run is resumable: a module whose compiled file sits beside an
identical source is not rebuilt. One price takes about four minutes and
7.5 GB, so the whole menu takes about a day on two workers.
Until one full run has finished, the twelve-place bound stays open.

```sh
python3 checked/check_full_prices.py WORK CARDS --jobs 2
```

`CARDS` is the twelve-place card stream, the file that
`visit_search.write_cards(out, 12)` writes before every search. The generators are in
[full_supply_rows.py](checked/full_supply_rows.py).

[check_full_eleven.py](checked/check_full_eleven.py) does the same at
eleven places: 268 prices, cap 251, `MenuCut.direct11_all` and
`Load11.minimum`, giving 369 moves. Its corrections are about sixty times
larger (89 tables, 1,033,413 raised boards, 16,705,109 incoming moves),
so each table is its own module with its own location proof, and a price
module loads only its own table. Some finishes at eleven places have no
address in the grid. [raised_full.cpp](checked/raised_full.cpp) is
`raised_rows.cpp` with the search's full-supply switch on, so it skips
them as `visit_search --full-supply` does; the indexing proof rules them
out in Coq. At twelve places it writes exactly the same corrections as
`raised_rows.cpp`. Until a full run has finished, the eleven-place bound
stays open too.

```sh
python3 checked/check_full_eleven.py WORK CARDS11 --jobs 2   # CARDS11 from write_cards(out, 11)
```

[FinishRows.coverage](checked/FinishCards.v) generates candidate
finishes from the required number of occupied places. Put the lighter
branch first. If the two branches have the same load, keep both orders.
For the height-five tree with three occupied places and its root
covered this gives 65 candidates before checking card addresses.
This list may include impossible boards. The checker may discard
a missing address only because the indexing proof covers the blank
board and every legal successor in the stock. Induction on the walk
then gives an address at every step.

[Endpoints.certify](checked/FinishCards.v) checks a zero at the start
in the last supply stage and a lower bound at every listed finish in
stage zero. It combines these tests with the graph and correction
proofs for the very same price table. The result is
`BoardPrice.checked` for one menu entry. The proof that these checks
suffice applies to any height. The controls include a price one too
high, a nonzero start and a price that works only in the wrong stage.
The full numerical replay of the menu remains open.

[The independent endpoint check](checked/finish_rows.py) starts
with bare and covered leaves. At each fork it pairs the child trees
in every possible split of the load, keeping only one order for
equal loads. It looks up each pair in the exported grids. At height
five it requires a covered root. All candidates used by these price
rows have addresses. At load three there are 45 distinct shapes
after removing repetitions from the 65 candidates above.

For each schedule and shape take the larger of its graph price
and the stage-zero correction on that particular shape. The
minimum over finishes matched the requested price in every row.

| Places | Price rows | Finishes across rows | Rows needing a correction at the finish | Finishes needing one |
|---|---:|---:|---:|---:|
| 11 | 84 | 315,902 | 66 | 784 |
| 12 | 72 | 331,792 | 40 | 40 |

For example, under 9, 9, 9 one of the 45 shapes has a graph price
below 197. Omitting its correction loses the quoted bound. A price
at the endpoint is a lower-bound certificate only after checking
the start and every permitted move as well. Matching the minimum
here does not supply a walk attaining it. This replay checks the
exported data separately from the numerical kernel replay.

The independent calculation uses a priority queue at each change of
supply. It seeds the next queue with all previous distances allowed
to cross at that load. It matched 5,577,054 exported predecessor
prices in eleven places and 4,082 in twelve, including repeats and
free changes. These counts include comparisons already settled by
a correction.

[CardDistances.sound](checked/CardDistances.v) proves that successful
binary checks imply the original distance test over all numerical
addresses. Address zero reads card one under the original conversion.
Holes read zero even when the price table contains an entry there.
[CardQuotes.certify](checked/CardQuotes.v) checks the price at the
stage of the request. It rejects a charge taken from the wrong stage
when that stage alone pays enough. The proofs justify these tests
in general. The complete price columns, initial and finishing tests
and drawer checks still require numerical kernel verification before
the lower bounds of 369 and 344 follow.

### Which tickets does the visit search need?

The [two walks in the book](../../../monograph/tree_offers.tex) reach
the same leaf. They let you try the comparison with a pencil.
At floor one the long walk still remembers a high of three. At floor
two both walks remember nothing. On the next placement the two
entries for floor two become two, even on the walk that once had three.

[Offers.lines](checked/Offers.v) proves that comparing all the entries
with blanks read as zero is equivalent to covering all the suffix peaks
at every positive floor. The whole walk still has to fit the stock.
The same next load preserves the comparison. On the empty board the
start ticket covers a return for free. On a general graph a second
card labelled zero could have different arrows. It still needs a ticket
on that very card.

[Drawer.quote](checked/Drawer.v) checks the finite version. Supply
the graph, its loads, the finishing test, the time limit and stock,
the drawer on each card and the final offers. For every ticket before
the deadline, every arrow has to lead to a covered ticket. At a finish
an offer has to cover the ticket, even at the deadline. The checker
uses the actual destination load to write a new list of highs. A
shorter list is padded with zeroes for comparison. The proof follows
an arbitrary walk from the empty start. At each step the representative
takes at most the elapsed time. The induction works even if the drawer
contains tickets no walk could earn.

Try it on a fork with two leaves. Both leaves must be down to place the
parent and both must come back to leave it alone. In four moves the
checked offer list for that finish is empty. In five, put down the two
leaves and the parent and pick the leaves back up. The checker also
accepts a free offer for that same five-move test. It only promises
that **every walk has an offer**, so that free ticket cannot establish
a route. Removing the ticket on one side of the fork fails even if
the other side can still reach the parent.

Run `python3 checked/check_supply.py` for the general proofs and the
fork, including the kernel replay. The
[additional tests](../../../tests/test_tree_offers.py) send damaged
drawers to the C++ check and compare packed entries against backward
counts on the original walks.

The large runs use a separate check in [visit_search.cpp](visit_search.cpp).
It reads the saved tickets in card order, unpacks each high and looks
for coverage without using the queue, packed update or packed comparison.
It checks arrows to empty as well as those the search actually queued.
The counts below refer to visits to a card with a particular ticket.
The same arrow can have many tickets. These are program checks on
the supplied graphs. The large drawers have yet to pass through the
formal checker.

| Stock | Tickets | Required arrows | Finishing tickets | Final offers |
| ---: | ---: | ---: | ---: | ---: |
| 11 | 6,259,902 | 44,220,645 | 1,882,258 | 606 |
| 12 | 19,999,659 | 155,755,664 | 7,330,984 | 1,910 |

Both graph streams were rebuilt and matched the saved digests. To
repeat the calculation, use the two `visit_search.py` commands above. The graph
format uses native byte order. These are the SHA-256 sums of the
little-endian inputs to the replay, in order of increasing stock.

```
5125973b049d16219a11299c360afde40310604f1c467eb06666baef5d0a6812
b540ae5f73e74745caf6e1f8cbbc8e9c113e7ae3ec45fce0bcaa39baa3e0c953
```

[VisitCards.v](checked/VisitCards.v) starts with a play on numbered
vertices. Its projection records the initial empty board and the number
of pennies after **each** move. For a valid graph and a table that
passes the drawer check, every legal play within the move limit ending
with the root occupied has a matching offer. It fits the play's loads
and leaves at most as many pennies on the board. The one-leaf example
passes with the destination present and fails the check when it is
missing. Run `python3 checked/check_supply.py` from this directory.
Applying this proof at height six still requires checking the large
tables themselves.

### Getting a schedule back from a table entry

[Plan.v](checked/Plan.v) adds a second specification of the answer.
It mentions no heights measured above floors, comparisons, sorting or
discarding rows. A leaf goes from zero to one. At each fork interleave
the two child schedules in any order, add one, then count back one at a
time to the held count. A child waiting for its own lift keeps its
current whole load. The scan stops before adding the final parent.
At that point both child roots must stay and one more penny must fit.
The clean test also reserves a place throughout the scan.

* Starting with any such schedule, choose rows for the child schedules
  by induction with the same counts and only compulsory reports.
  Each report for one side and each joint demand appears on the actual
  interleaving by Hills.due. Adding the parent and counting down
  preserve the comparison by Finish.finish_high. The leaf is immediate.
  This proves covers_plan.
* In reverse, take a row. Build its child schedules within their reports.
  The one order from Hills.one_walk meets every floor simultaneously.
  Prune.at_parent therefore gives a schedule for the parent within its
  reports, with exactly its declared counts. Again the leaf is immediate.
  This proves row_plan.
* Apply both arguments at the final pair. Every load appears as a high
  at floor zero and every such high is bounded by a load that occurs.
  Thus the peak test is equivalent to a bound on every frame, with
  the stated reservation. Plan.room_test and Plan.run_test prove the
  equivalence for the full and executable tables. Run check_corners.py
  above to replay these results.

## From counts to plays and back

[Assign](checked/Assign.v) makes a move list for every schedule. It carries
one extra promise at the end of a branch. All outstanding lifts can be
performed without another placement. A retained root lets us carry out
the two promises immediately. A root still due back must itself come off
first. Each interleaving of frames translates to an interleaving of moves
on disjoint branches. Moves plus occupancy counts placements twice.
Since reaching both child roots requires every site below the root, the
count excludes a second placement on any site.

In the reverse direction, [Extract](checked/Extract.v) reads a normalized
play in blocks. After a placement, the first lift outside that branch
could have crossed the placement, contradicting normalization. Thus one
branch can extend its schedule while the other waits. The count at the
next cut comes from Pending. Each intervening lift costs one frame and
removes one penny.

[Converse.decides_both](checked/Converse.v) applies this argument from
the empty board to the last cut before the root. For height `h+1`, stock
`1 ≤ s ≤ N` and cap at least `s`, the two Boolean answers are equivalent
to actual numbered plays attaining the visit and clean floors. The visit
must hold the root after exactly `2N-s` moves. The clean play must have
the root alone after `4N-1-2s`. In particular a negative answer excludes
all such plays, including interleavings absent from any displayed witness.

[Speed](checked/Speed.v) fuses candidate generation with pruning and
stops comparisons as soon as the answer is known. The proof checks
equality with the original table and both boundary tests, including
the immediately smaller stocks. [Least](checked/Least.v) gives the
transfer to legal plays. Neither proof assumes any C++ output.

[Printed](checked/Printed.v) puts both tests together at heights one
through nine. At eight, 36 places suffice to visit and 37 to finish
clean at their respective floors. At nine, the numbers are 52 and 53.
In each case the smaller stocks are ruled out as well. Run
`python3 checked/check_corners.py --printed` from this directory for
the full kernel calculation, including [Fast8](checked/Fast8.v) and
[Fast9](checked/Fast9.v). This answers a question about the first stock
to attain a time bound. It does not determine the least time at every
smaller stock.
