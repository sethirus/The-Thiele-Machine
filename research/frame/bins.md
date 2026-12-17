# How far apart must the answers be?

On the clean chain a single register can hold two labels. On sixteen
links this can save four moves. Can it change the exponent as the chain
grows? [Counting the labels](overlap.md) already rules that out if only
a few extra labels are present at once. Here we can let **all** the
registers hold mixtures at once, provided the labels lie in a small
enough number of short intervals. The intervals can move on every turn.

For example, if each register holds labels at most a thousand links
apart, take one interval per register. A faster exponent would require
many labels very far apart at the same time. We give the precise
condition below. Whether that condition can be put to use is open.

## One division of the chain for the whole run

Start blank. A move toggles one label in one register. For j above
one, another register must hold j−1 alone. No erasure or addition of
one register to another is allowed. Finish with just label n in one
register and the others blank. The lower bound even allows several
copies of n in separate registers at the end.

After each of T moves suppose the live labels in 1 through n fit in
at most p intervals [x,x+D]. Each covers D edges. Let L, m, r be
integers with L and r positive, m nonnegative, and

    mL < n,        T (pD)^r < L^r.

Then **T is at least the ordinary clean penny time for m+1 links
in p+r places**. The projected board need not identify which register
holds a label.

1. Put a cut after just one label in each successive band of L labels,
   using the first m bands. There are L^m choices. For a particular
   board call cuts inside a covering interval bad. At most pD positions
   are bad. If b positions are bad, at most L^m (b/L)^r choices have
   r or more bad cuts. Indeed, specify r such positions in order.
   Their bands are determined and at most L^(m−r) completions remain.
   If r exceeds m there are no such choices.
2. Sum that bound over the T boards. Strict inequality leaves one
   fixed choice with fewer than r bad cuts on every board. No
   independence between boards is required. The number of occupied
   sections is at most p plus the number of distinct bad cuts. Every
   occupied section either contains the start of a covering interval
   or begins just beyond a cut inside one. Overlapping intervals can
   charge the same cut only once.
3. Put a penny in each occupied section. Ignore labels above n. A
   toggle inside a section after its first site has a surviving key
   in that section, so its penny stays put. At the first site the key
   is in the preceding section, unless this is link one. Thus every
   change is legal. Skip unchanged boards. The board starts empty
   and finishes with only penny m+1. Apply the clean penny lower bound.

Using new cuts per move here would be wrong. A stationary label could
appear to move.

## Consequence for long chains

Take n = 2^s, S = s+1 registers and p = S+e. For T ≤ 2^(2s)
pick nonnegative integers d and r with pD ≤ 2^d, r² > 2s and
h = d+r ≤ s. Use L = 2^h and m = 2^(s−h)−1. The strict inequality
holds because T (pD)^r ≤ 2^(2s+dr) < 2^(hr). The new ordinary
walk has 2^(s−h) links and s+1+e+r places.

Take q > 0 and R ≥ 1 satisfying R^(−q)+(1+R)^(−q) = 1. Write
C = 2^(1+1/q)/R. The [ordinary price inequality](overlap.md) gives

    s ln C ≤ ln T + h ln C + (h+e+r) ln R.

The h appears twice. Losing h levels both shortens the chain and
increases the excess stock relative to its new minimum.

Use the attaining q in [Yokoyama's ordinary growth result](overlap.md).
For e = o(s) and log₂(max(1,D)) = o(s), choose the smallest possible d
and r = floor(√(2s))+1. Then h and e+r are o(s). Ordinary plays fit
the cover, and the three-part recursion already gives 3^s moves, so
the optimum meets the time cap. Squeezing between the inequality and
the ordinary optimum gives the same exponent log₂ C for the restricted
optimum. A finite time saving is compatible with this limit.

Conversely, fix δ > 0. Choose 0 < η < 1 with
η(ln C + 2 ln R) < δ ln 2. For all sufficiently large s any play with
T ≤ C^s 2^(−δs) must have a board with **more than S+floor(ηs)
distinct labels mutually farther apart than floor(2^(ηs))**.
Otherwise take D = floor(2^(ηs)), start each interval at the leftmost
uncovered label and continue greedily. These starts are mutually
farther apart than D. This gives a cover with e = floor(ηs) on every
board and d = ηs + O(log s), contradicting the inequality. The time
cap follows from C ≤ 3.

For a play reduced to two labels per register, assign each separated
label to a register containing it. At least floor(ηs)+1 registers
must each hold two of them simultaneously. The [clean reduction](Overlap.v)
can only shorten a play. The conclusion about the number of paired
registers is for the reduced play. An unrestricted row could contain
many of the separated labels.

## What was checked

* [Bins.v](Bins.v) proves the count by induction on bands, selects
  the common cuts, constructs a legal play and uses the book's
  `knill_recursion`. See `Bins.local_cost` and `Bins.powers`.
* [BinRate.lean](BinRate.lean) checks the logarithmic inequality and
  the limit assuming a matching ordinary upper limit. Its extra stock
  parameter is e+r. The handoff matches the one-link and split clauses
  of Coq's `cost` with `Price.one` and `Price.split` in [OverlapRate](OverlapRate.lean).
  That correspondence, the choices of parameters and the separated
  label corollary are written arguments. The ordinary optimum uses the
  six external sources pinned in [the earlier check](check_overlap.py).
* Run `python research/frame/check_bins.py` for fresh Coq, coqchk and
  Lean checks. Run `python -m pytest tests/test_bin_cuts.py` for small
  exhaustive cases including all 243 divisions with five bands of
  width three on the 67-move witness. Neither test establishes the
  unrestricted exponent or historical priority.
