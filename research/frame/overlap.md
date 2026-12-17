# How many labels have to share the registers?

Use the zero-erasure chain of T30b. Every register starts blank. To
toggle label j above 1, another register must hold just j−1. Label 1
needs no key. A move changes one label in one register. There is no
row addition. Ask for label N alone with every other register blank.

At any time count **distinct labels present anywhere**, including hidden
ones. Call the largest count P. Five rows holding 2, 4, 6, 8 and the
pair {2, 10} use only five distinct labels. Replace the pair with
{9, 10} and the count becomes six.

* With S registers and no further restriction, the clean time T satisfies
  N⁴ ≤ T³ (417/400)^(3(2S−1)). At minimum stock S = 1+⌈log₂ N⌉ this
  implies Ω(N^1.21323). This is a lower bound.
* For N = 2^s and S = s+1, allow at most S+b(s) distinct live labels
  with b(s) nonnegative and b(s)/s tending to zero. The optimal clean
  clock has **the same exponent as ordinary reversible pebbling**.
  This includes the case of one pair at a time, even if the pair
  changes on every move. A shorter schedule can still exist.
* A fixed improvement in the exponent would therefore require a linear
  excess of distinct labels at some instant. Whether that much mixing
  suffices is open. So is the exact exponent without a restriction on P.
  The 89 versus 91 first visits have a different endpoint.

## Count the labels

Follow the union of the register contents with an ordinary penny per
label. A toggle can add a label, remove it or leave the union unchanged.
In the first two cases the key for the toggle is on the ordinary board.
A birth has room because the board **after** the move fits. Skip every
unchanged board. This gives a clean ordinary walk of at most T steps
in P places, even if the original rows contained long sums.

For the bound independent of P, circle the empty and singleton
appearances on each row, as in the five-register chapter. Between
consecutive circles keep only labels named at one end or the other.
All rows begin and finish circled. A needed key was a singleton and
survives. A suppressed flip makes no change, and a retained one remains
legal. Thus at most two labels per row suffice without increasing time
or changing any final row. Apply the union argument in 2S places.
There is no claim that 2S ordinary pennies fit in S physical registers.

[Overlap.v](Overlap.v) strengthens the original compression argument to
preserve the **entire terminal board**. The old statement only guaranteed
membership of whole answers. Its `price` proof turns any path under
the specified union bound into the book's actual `play`, then invokes
`knill_recursion`. Its `unrestricted` proof applies this to the compressed
path. The predicate `clean` even allows repeated final copies of N on
separate rows, since their union is still exactly {N}.

## Count the ticks

For a clean penny recipe of length t on n links with p places, let
d ≥ 1, r ≥ 1. Choose positive weights a+b = 1 satisfying
a^(1−d) ≤ 1+r and b^(1−d) ≤ r. Then

    n^d ≤ t r^(p−1).

The unit recipe costs one and has at least one place. For a split into
m and g links the three recipes are (m,p), (m,p−1), (g,p−1).
Convexity applied to m/a and g/b gives

    (m+g)^d ≤ (1+r)m^d + r g^d.

The three induction bounds on the right add up to exactly the required
time allowance. For d=4/3 choose a=11737/100000, b=1−a, r=417/400.
Cubing the two weight tests reduces them to rational comparisons.
Take p=2S and cube the bound. At minimum stock 2S−1 ≤ 3+2 log₂ N,
giving exponent 4/3 − 2 log₂(417/400) = 1.21323856… .

For any q>0 take the root r≥1 of r^(−q)+(1+r)^(−q)=1. Use those
two terms as b and a respectively, and d=1+1/q. At N=2^s, p=s+1+B,

    (2^(1+1/q) / r)^s ≤ T r^B.

[Yokoyama's source](https://github.com/yokoyama-lab/reversible-pebbling/tree/6ee99d6b692ebb57702f49697058593b6686d2d9/RevPebbling)
supplies an attaining q for which the base on the left is the
ordinary clean growth constant c. Here is the correspondence I used.

| Lean file | Reading at this revision |
|---|---|
| RowExact | `gameF_eq_fRow_all` takes 2^(s+1) links and s+2 places. Shift the index by one. |
| BlockSim | `c` is `growth` of fRow. |
| GrowthRate | `tendsto_logSeq` and `growth` use log(fRow(s+1))/s, then exponentiate the limit. |
| CriticalRoot | `G` is the sum of the two weights above. |
| Final | `Vset` uses 1/q − log₂ r and `c_eq_two_rpow_kappaStar` gives the base. |
| KappaAttainment | `rhoc_spec`, `Vf` and `c_eq_at_maximiser` give the required witness. |

Thus log T ≥ s log c − B log r. Since the ordinary play is available,
its log time divided by s bounds the optimum from above and tends to
log c. For B=o(s) the two limits agree. In particular, any schedule
with T ≤ c^s / 2^(δs) for δ>0 must have B ≥ δs/log₂ r. Here r>1
because the root equation at 1 has left side greater than 1.
The same exponent comparison extends between consecutive powers
of two at minimum stock. The finite bound loses at most one extra
factor r for rounding the stock, and the clean penny price list is
nondecreasing in the requested length at fixed stock.

[OverlapRate.lean](OverlapRate.lean) checks the real inequalities and
the limit given the matching penny upper limit and root. The translation
between kernels is by inspection. Map Coq `cost_one` to Lean `Price.one`
and `cost_split` to `Price.split` on the three translated subtrees,
preserving all three indices. Coq can return a cheaper recipe, so
`loss` includes u≤T. The numerical bound also increases with time.
The upstream limit and attainment are cited results. No automatic
translation or replay of that external Lean project is assumed.

Run `python research/frame/check_overlap.py` to rebuild the four Coq
files, run coqchk and check the five Lean assumption reports. Add
`--online` to compare all six external files by SHA-256. The source
comparison makes no claim of priority.

## What one pair buys at five registers

To toggle label j in row R read Rj below. Start empty. A different
row must supply the key, even when R already has one label.

```text
A1 B2 C3 D4 E5 C3 C6 B2 B7 A1 A8 B7 B9 C6 C10 E5 E11
B9 B12 E9 E11 C10 C13 E9 E14 C13 C15 D16 C15 C13 E14 E1 C13 C2
E1 E3 D4 B4 E3 E1 C2 C9 E1 E10 C9 C11 B12 C5 C11 E6 C5
C9 E10 C7 C9 A1 A8 C5 C7 E2 E6 C3 C5 B4 C3 E2 A1
```

At tick 28 D gains 16 while still holding 4. At tick 37 E holds
3 and D can let go of 4. After 67 moves only D holds anything.
Exactly 19 intermediate boards have six distinct labels. A five-label
limit would force 71 or more moves by the union argument.

| Allowed pairs | Last disjoint radii | From empty | From the answer | First intersection |
|---|---|---:|---:|---:|
| 0 | 35 and 35 | 5,998 | 554 | 71 |
| 1 | 33 and 33 | 116,824 | 13,564 | 67 |
| 5 | 33 and 33 | 9,115,354 | 1,041,546 | 67 |

[The search](overlap_clock.cpp) alternates complete breadth-first
layers from empty and from the clean target. Every move is its own
inverse since the key is in another row. Two balls of radii i,j
intersect exactly when the distance is at most i+j. Row permutations
preserve legality and the endpoints up to renaming. Pack the sorted
rows as five bytes, each indexing the blank, 16 singleton or 120
two-label words. Hash collisions still require full board equality.
There is no limit on how often each register may change.
The zero-pair search permits duplicate singletons. Collapsing those
duplicates gives a penny play by the union argument, and any penny
play works in the zero-pair search. Their optima agree.

To justify the cutoff, delete labels above 16 everywhere and skip
their toggles. Every retained key survives. Apply clean compression
for the unrestricted case. For zero or one pair, the original plays
here already have at most two labels per row. These are computational
minima. The kernel checks above concern the simulation and inequalities.
The numerical search can be run alone with
`python research/frame/check_overlap.py --clock-only`.
