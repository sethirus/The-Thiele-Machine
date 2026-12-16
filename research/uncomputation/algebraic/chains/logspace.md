# Chains in O(log k + log n) bits, polynomial time, no erasures

The question left open in [README.md](README.md): can a chain of n steps over k values be computed with no erasures, in O(log k + log n) bits of room and time polynomial in n and k, all at once?

**Answer: yes.** The construction isn't algebraic. It walks around a tree of the chain's configurations, the idea of Lange, McKenzie and Tapp's reversible simulation. Three changes adapt it to straight-line register programs: the walk reads the tables in a fixed order, it runs a fixed number of steps (one full cycle), and a counter modulo K makes it catalytic. With b = ⌈log₂ k⌉, K = 2^b and ℓ = ⌈log₂(n+1)⌉:

| instruction set | room (bits) | operations | erasures | starting contents allowed |
|---|---|---|---|---|
| additions plus input-controlled permutations of a register | 3b + ℓ + 2 | 2^(b+ℓ+1)·(n+2) + 1 < 8k(n+1)(n+2) + 1 | 0 | anything, in every register (catalytic) |
| additions only (the instruction set of [../README.md](../README.md)) | 4b + 2ℓ + 4 | 2^(b+ℓ+1)·(2n+2) + 1 < 16k(n+1)² + 1 | 0 | anything, except one temporary register of b + ℓ + 2 bits, which starts at 0 |
| additions only, borrowing the counter | 3b + ℓ + 2 | L(7mn + 2) + 1 with L = 2^(b+ℓ+1) and m = 2L | 0 | anything in every register |

Started from all zeros, each program leaves every register at zero and x_n in the output register. That is the setting of the penny game. Reversible pebbling needs at least ⌈log₂(n+1)⌉ slots of b bits there, which is b·ℓ bits however long it runs (the chain law with no marks; `tables.md`, "S clean").

The time bound is polynomial in n and k. It is *not* polynomial in n and b = log k. When a value is b bits wide, the walk costs about 2^b per link. That is the exponential time of Lange, McKenzie and Tapp. Their simulation already runs any computation of s bits reversibly in O(s) bits and time exponential in s, as Williams describes it; with s = log₂ k + log₂ n that time is polynomial in n and k. What this note adds is the form: straight-line register programs that read the tables in a fixed order, run a fixed number of steps and can start from any contents. The regime in which Bennett's schedule is conjectured optimal is untouched (see "What this doesn't settle").

## The model

A chain: x_0 ∈ [k], x_i = f_i(x_(i−1)) for i = 1..n, with read-only tables f_i : [k] → [k]. Values are padded to K = 2^b by f_i(y) = y for y ≥ k, which doesn't change x_n.

Registers are integers modulo 2^w, for a width w in bits. Room is the sum of the widths. The program counter is counted separately, as in [../README.md](../README.md).

- **Additions** (`'add'`): R_t ← R_t + g(R_a, R_b, I) mod 2^(w_t), with t ∉ {a, b}, at most two registers read, and at most one input item I. An item is x_0 or one whole table f_j. The function g is arbitrary. This is the instruction set of the tree and chain studies.
- **Input-controlled permutations** (`'perm'`, catalytic set only): R_t ← π(R_t), where the permutation π of [2^(w_t)] may depend on at most two other registers and one input item. The program here uses only π depending on one table. Additions are the special case of translations, and the tree study's scaling R_t ← αR_t is another case.
- **No erasing instruction.** Neither set has a `wipe`. Every operation is a bijection of the whole register file. An addition is undone by subtracting the same g; it reads only registers it doesn't change, so g can be recomputed. A permutation is undone by π⁻¹.
- **Fixed reads.** The program is straight-line. Which registers and which item each operation reads is fixed in advance. The verifier enforces this: each operation is handed only its own registers and its own item.

Correctness means: for every instance and every allowed starting content, every register returns to its starting content except the output O, which gains x_n mod K.

## The construction

**The tree.** Its vertices are (i, y) for levels i ∈ [0, 2^ℓ) and values y ∈ [K], plus a root ρ. For i < n the parent of (i, y) is (i+1, f_(i+1)(y)). Each (i, y) with i ≥ n is a child of ρ. Levels n+1, … are dummy leaves that pad the number of vertices to a power of two. The children of (i, y) are ordered by value. The children of ρ are ordered (n,0), (n,1), …, (n,K−1), then the dummies. The ancestors of (0, x_0) are (1, x_1), …, (n, x_n), ρ. So x_n names the child of ρ whose subtree holds (0, x_0). The tree has V = 2^ℓ·K non-root vertices and L = 2V = 2^(b+ℓ+1) *darts*: (i, y, ↓) enters a vertex from its parent, and (i, y, ↑) leaves it for its parent.

**The tour.** T is the Euler-tour successor on darts:
- (0, y, ↓) → (0, y, ↑). Level 0 has no children.
- (j, y, ↓) with 1 ≤ j ≤ n → (j−1, y′, ↓), with y′ the least value having f_j(y′) = y. If there is none, it goes to (j, y, ↑).
- (j−1, y, ↑) with 1 ≤ j ≤ n → (j−1, y′, ↓), with y′ the next value above y having f_j(y′) = f_j(y), the next sibling. If there is none, it goes to (j, f_j(y), ↑).
- A child of ρ going up → the next child of ρ, cyclically, going down. A dummy going down → the same dummy going up.

The Euler tour of a tree is a single cycle through all its darts. The verifier also checks this on every instance (`check_single_cycle`).

**Fixed reads by phases.** Let A_j = {(j, ·, ↓), (j−1, ·, ↑)}. T moves the darts of A_j using only f_j. The sets A_j for j = 1..n, A_0 = {(0, ·, ↓)} and A_* = {children of ρ going up, dummies going down} partition the darts. Their images B_j = T(A_j) partition them too. Register D holds a dart and a phase bit φ, in b + ℓ + 2 bits, and every code is a valid pair. Define Π_j: (δ, 0) ↦ (Tδ, 1) and (Tδ, 1) ↦ (δ, 0) for δ ∈ A_j, and the identity elsewhere. Π_j is an involution that reads only f_j; Π_0 and Π_* read nothing. Their supports (A_j × {0}) ∪ (B_j × {1}) are disjoint, so the Π_j commute. One sweep Σ = Π_* Π_n ⋯ Π_1 Π_0 sends (δ, 0) to (Tδ, 1) and (δ, 1) to (T⁻¹δ, 0). Follow it with a flip of φ: one *tour step* sends (δ, φ) to (T^(±1)δ, φ), forward when φ = 0 and backward when φ = 1. Π_0 is merged into the operation for f_1, and Π_* and the flip into the operation for f_n. So a step is n operations, operation j reading f_j only.

**The program.** Registers are D, a counter C of b bits and the output O of b bits. Repeat L times:

1. O += s(φ)·C·([dart = (0, x_0, ↑)] − [dart = (n, 0, ↑)]), with s(0) = +1 and s(1) = −1. This reads D and C, and the item x_0.
2. C += [dart = (n, z, ↑) for some z ∈ [K]]. This reads D.
3. One tour step: D ← Π̂_j(D) for j = 1..n, where Π̂_j reads f_j.

Then, once: O += φ (reads D).

**Proof of correctness.** Fix any starting content (d, φ) of D, c of C and o of O. Each tour step moves the dart one place along T if φ = 0, or along T⁻¹ if φ = 1, and φ never changes. T is a single cycle of length L, so the L steps visit every dart once and D returns to (d, φ). Exactly K of the visited darts are ascents (n, z, ↑), so C gains K ≡ 0 and returns to c. Write ℓ* = (0, x_0, ↑) and A_z = (n, z, ↑). Line 1 fires twice: at ℓ*, with value C = c + (ascents seen before ℓ*), and at A_0, with the corresponding value. So O gains s(φ)·N, where N is the number of ascents met from A_0 (included) up to ℓ* (excluded), counted in the direction of travel. The starting point cancels in this difference, modulo K.

- *Forward (φ = 0).* Going forward from A_0 the tour meets A_0, then the subtree of (n,1) and A_1, and so on. ℓ* lies inside the subtree of (n, x_n), after A_(x_n − 1) and before A_(x_n). So N = x_n. When x_n = 0 the walk meets all K ascents and wraps around, and N = K ≡ 0.
- *Backward (φ = 1).* N counts the ascents in the forward interval (ℓ*, A_0]. Together with [A_0, ℓ*), that covers every ascent once, with A_0 counted twice. So N = K − x_n + 1, O gains −N ≡ x_n − 1, and the final O += φ adds the missing 1.

So O ends at o + x_n mod K, and D and C end as they started, for every starting content. ∎

**Additions only.** Π̂_j is a permutation of D chosen by f_j. With additions it needs a temporary register U of the same width that starts at 0: U += Π̂_j(D), then D −= Π̂_j⁻¹(U). That turns (d, 0) into (0, Π̂_j d). The next table's operations go back from U to D, so the dart ping-pongs between the two registers. Each operation is an addition into a register it doesn't read. There are nL ping-pongs, an even number, so the dart ends in D and U ends at 0. If U starts dirty the result is wrong; the verifier confirms this as a negative control.

**Additions only, with no blank temporary.** The ping-pong failure applies to that particular program. The following replacement works for every table-controlled permutation, regardless of the starting dial and counter. See [the proof printed in both editions](../../../../monograph/borrow_counter.tex) and [the general Coq proof](../../../frame/BorrowCounter.v).

Write the counter as r + tH, where H = K/2, 0 ≤ r < H and t is zero or one. A conditional change of floor adds H and preserves r. For distinct dial values a,c, use three operations.

1. Add (a−c)t to D.
2. Add H to C if the dial now reads a.
3. Add (c−a)t to D, reading the **new** floor.

Exactly (a,0) and (c,1) exchange places. All other points keep the same floor, so their two displacements cancel. Repeat with c and a interchanged and finally change floors at either dial value. These seven additions exchange a and c on both floors and return C. For equal partners perform seven zero additions.

For each fixed input table, repair its permutation of the m dial values by replacing value i with the current value at position i and vice versa throughout the list, for i = 0,…,m−1. Earlier positions stay correct by injectivity. The final list is the identity. Perform those m exchanges in reverse order to get the original permutation. Each instruction reads the same one input item and the other register. The pair for its position is a function of just that table. Python caches the result for speed during simulation. The abstract model prices the entire function as one operation. It does not bound the host memory or time needed to compute it.

In the tour, m = 2L. The count is L(7mn + 2) + 1, polynomial in n and k and slower than the two original constructions. After each block the client sees exactly the same dial and counter as after the original permutation. This proves the replacement independently of which tour is used. TOUR separately tracks the traversal, its bit-read variant and their costs.

**Costs.** The general program has L·(n+2) + 1 operations and the additions-only program L·(2n+2) + 1, with L = 2^(b+ℓ+1) < 8k(n+1). `logspace_table.py` checks these formulas against the generated programs for n = 1..11 and k ∈ {2, 3, 4, 5, 8, 9}. The program counter needs ⌈log₂(ops + 1)⌉ ≤ b + 2ℓ + 3 bits. Charging it too still leaves O(log k + log n). The control is a step counter and a phase within the step, both plain counters.

## What the ordered walk proves

Try two tables on the numbers 0 and 1. One always gives 0. The other
swaps 0 and 1. Use the constant table first. Both inputs now travel
together and end under branch 1. Reverse the two tables and they
both end under branch 0. The branch with neither input still gets a
visit. Forgetting it would change the clock.

[The ordered visit proof](../../../frame/ChainTour.v) starts with the
last table at the top of the tree. Give each edge a downward and an
upward visit. At the bottom only the upward visit from the starting
value rings the star. Suppose the lower rows put it in the subtree at
value x. The next table sends x to exactly one parent. Listing each
parent's children in order therefore puts the star under exactly that
parent. This is induction on the list of tables, including constant
tables and tables with empty branches.

Cut the walk at the upward visit from branch 0. Count that bell first,
then the bells from branches 1 through K−1. If the answer is positive,
the star precedes its own bell and we have counted exactly the answer.
If the answer is zero we have counted K, which is zero on this dial.
The proof checks that ignoring silent events preserves the two readings
even when the cut is moved or the order is reversed. It counts the
silent events on the clock. Summing over the parents counts each child
once. Each row contributes 2K steps and each spare contributes two.
With n tables and K times (2^ℓ − n − 1) spares, the total is 2K·2^ℓ.

For the turn itself, tag each pair of exchanged settings by its group.
On the reverse end use the tag of the predecessor. Exchanging a pair
preserves that tag, so a sweep through all groups acts exactly once.
The final phase flip restores the direction bit. The [turn proof](../../../frame/LocalTurns.v) connects the local
rules to the ordered events. The [gate tests](../../../../tests/test_bit_tour.py)
exercise the emitted operations on bounded inputs.

### Why the local turns give that very list

Give each vertex two cards, one pointing down into it and one pointing
up out of it. Spread its children in order. Starting at the down card,
draw an arrow to the first child's down card, then from each child's up
card to the next child's down card, and from the last up card to the
parent's up card. With no children draw just one arrow straight across.
This is exactly the least-child and next-sibling rule. The children of
value y at level j are the values in increasing order that table j sends
to y. Every child has exactly one such parent, even when the table is
constant. Reading that single table suffices in either direction.

Follow those arrows. At a leaf we get the two cards in order. If each
child takes us through its own list and back to its up card, the arrows
above put those lists between the parent's two cards in precisely the
order written down. This is induction on height, including empty lists.
At the root link the top row in order, then the spare pairs, back to the
first top card. Cut just before the up card of top value zero. We now
see its bell, every remaining top branch, the spare pairs and finally
the part of branch zero before its bell. This is the cut used for the
counter proof above.

Why is there no second circuit somewhere else? Each card below the top
has an ancestor one row higher by applying that row's table. Repeating
gets to a top card. Thus all the cards occur. There are two cards for
each ordinary vertex and two per spare. That is exactly the length
already counted, so there are no repetitions. Each card consequently
has exactly one predecessor and one successor. A reverse turn retraces
the same arrows. A different starting card only rotates this list.
Both the counter and the output read the current card before the turn,
so no extra visit is due on return. The whole list brings the dial back
to the very same card. The counter advances by K, which is zero modulo
K, and the corrected output gains precisely the chain answer.

Could we tell from the dial alone that the answer has been found?
Pick any reading of its cards that can only go up. Take one turn,
then follow the rest of the circuit home. The reading after that first
turn has to be at most the reading at home, because each remaining turn
can only take it higher. And we could have started on any card.
So the dial alone cannot make even one strict rise in the book's
ordering. Look at the output wire separately. We promised to give
the dial back. We never promised to give back the old answer.

### From the exchanges to the walk

Try one fork with three children, A, B and C. Put a penny on B.
Exchange the hub with A, then B, then C. The first exchange misses
your penny. The next takes it to the hub. The last puts it on C.
Put it on C to begin with and it ends on the hub. Start it on the
hub instead and the very first exchange sends it to A for good.

[Spokes](../../../frame/Spokes.v) checks the following argument for
all the forks at once. Decode a departure as a row, a value and a
direction. For fixed input, discard every exchange with a false test.
Exactly one parent test succeeds for each real child. Padded children
have their one fixed parent. The remaining exchanges at a fork
therefore list exactly its children in order.

* For an empty list the hub stays put. Otherwise its first exchange
  sends it to the first child. That child cannot occur again. Starting
  at the first child instead puts us on the hub with the remaining
  list to go. All later children skip this first exchange. Induction
  gives the whole cycle.
* Two hubs on a row have disjoint sets of cards. A downward departure
  goes to just one parent and no upward departure is a child. Each
  exchange stays inside its own set. This is why the other hubs can
  run before or after ours without changing our answer.
* After processing through row j we have touched only rows below j
  and upward departures on j. The next layer uses downward departures
  on j and upward departures on j+1. Induct up the rows. The root
  cycles the remaining downward departures, beginning with top value
  zero, followed by all other top values and the spares. Each spare's
  upward departure is untouched. Reverse direction before applying
  these cycles and we have exactly the arrows proved above.
* Each exchange undoes itself. Reverse the list, then reverse direction,
  and the two steps cancel the forward turn in reverse order. Apply
  this inverse to the two ends of every arrow of the cycle. The result
  is the same list walked backwards. Thus decoded_tour uses the actual
  order of the exchanges in both directions, for every starting card.

Two smaller proofs take us closer to the wires. To exchange distant
addresses, change each differing bit once. The path has no repeated
address because a changed bit stays changed. On a path A, B, …, Z,
swap A with B, exchange B with Z recursively, then swap A with B again.
A and Z trade places and B returns. The one-edge case is a single
swap. This proves the out-and-back instruction list by induction.

For addition, write the output as a low bit plus twice the rest. Add
the matching counter bit. Carry past a one on addition or a zero on
subtraction. Higher bits are tested first so all carry tests see the
old bits. The low output bit is now final. Apply the same argument
to the two shorter words. An overflow there is multiplied by two,
hence is a multiple of the original word's modulus. This proves
weighted for both signs and arbitrary starting words.

### Which wires does the program actually use?

Number from zero, starting at the low end of each word. Put
w = b + ℓ + 2. The dial starts at 0, the counter at w and the
output at w+b. The loans are A = w+2b and B = A+1. The first input
bit is at B+1. The input starts with the initial value. Entry y
in table j, now numbering the tables from zero, starts b(1+jk+y)
bits later. The last bit of the last entry is therefore the last
bit of the input. No entry is allocated for padding.

Here is the correspondence between [the compiler](bit_tour.py) and
[the Coq instruction list](../../../frame/TourProgram.v). In the Coq
files d means b and r means ℓ. Use d equal to the bit length of k−1
and r equal to the bit length of n. In particular k ≤ K and n < 2ʳ.

1. [Wires](../../../frame/Wires.v) runs each instruction on a bank
   of bits. A lane of the Python bitwise operations has precisely this
   semantics, including negation. The base cases of emit use zero or
   one control. Every two-control product reads two of the three
   distinct working wires. Splitting a list preserves its exclusion
   of those three wires. The four products thus see unchanged tests.
   The result at **every** address is the old bit except for the
   requested flip. The fuel parameter bounds recursion only. Each
   half of a list of length at least two is shorter, so starting it
   at the length never cuts off a split.
2. [WordPath](../../../frame/WordPath.v) tests the other dial bits
   and the extra guard at each edge. It proves that the only matches
   are the two endpoint words. The ordered list of differing bits
   is unchanged if we omit bit zero, since both endpoints have side
   one. Toggling the first difference removes exactly that index
   from the list. Conjugating the shorter exchange by this first
   exchange gives the two endpoints. This emits precisely the path
   followed by the reversed path without the last edge. An empty
   path does nothing. No extra guard bit can change along the path.
3. [TourLayout](../../../frame/TourLayout.v) decodes the actual
   binary tests. With side one the two endpoint words are 2h+1
   and 2e+1 for h = 2((j+1)K+z)+1 and e = 2(jK+y).
   The hook instead exchanges departures 2nK and 2u for
   nK < u < K·2ʳ. All fit w bits. The parent guard reads only the
   specified input entry. For padded y the instruction list omits
   all z except y and uses no guard. The enabled lemma proves that
   filtering this list gives exactly the ordered children of the
   padded function. The input survives each exchange, so induction
   on the list applies this same filter even in reverse order.
   Reversing the exchanges therefore gives the inverse. Bit one
   reverses direction, bit zero changes side. ChainTour.directions
   now gives the two walks proved above.
4. A reading tests 4u+2+p, where u is the place number and p the
   side. For the star, u is y in row zero and the initial value
   must equal y. For the first bell u is nK with no input test.
   These tests are disjoint since n ≥ 1. Exactly when the bell
   flag equals the side, add. Otherwise subtract. The counter
   increment tests bit one and the r bits starting at 2+d, precisely
   the upward direction and row n. The last repair tests bit zero.
   [RegisterBits](../../../frame/RegisterBits.v) proves that the
   decreasing order of targets in increment implements shift_word
   and the increasing order of suffixes implements accumulate.
   Both proofs preserve every other address. The separation lemmas
   in TourLayout give their hypotheses at these offsets.
5. The counter and output may be reduced modulo K after every
   reading. Replacing either by a congruent value changes each
   signed sum or increment by a multiple of K. Thus induction on
   the visits applies the integer calculation in Spokes.decoded_tour
   to the two b-bit words. After L visits we have the same departure
   and side, K more on the counter and, including the final repair,
   exactly the chain answer added to the output modulo K. Both
   loans and the entire input were already restored after each flip.

The arbitrary-size argument uses these component theorems and the
composition above. It assumes the ordinary semantics of Python and
the list translation. The [regression tests](../../../../tests/test_bit_tour.py)
also compare the two emitted lists instruction by instruction for
(n,k) = (1,2), (1,3), (2,2), including the final repair. Separately
they build the cycles directly for all tables at (2,2), (1,3) and
(2,3), exercise every side and loan pair, and test signed sums
through width four. The whole-table check covers all input and
register combinations at the three list comparison sizes.

### Counting the bit instructions without listing them

How many steps to check five bits? Split them into two and three. A
split uses four products and calls each side twice. One test takes one
instruction and two take eight. Three take 4 + 2(1 + 8) = 22. So five
take 4 + 2(8 + 22) = 64. The two borrowed bits go back each time, even
if the caller has left a half-finished product in one of them.

Let F(q) count a flip controlled by q tests. An empty test also takes
one instruction. For q positive take a power of two m with m ≤ q ≤ 2m.
After log₂ m balanced splits, the m groups have sizes one or two.
There are 2m − q singles and q − m doubles. Each group is called m
times, since every split calls each child twice. Above those groups
the products cost 4(1 + 4 + … + m²/4), zero if m = 1. Hence

    F(q) = 4(m² − 1)/3 + m(2m − q + 8(q − m)).
    3F(q) + 4 = 7m(3q − 2m) ≤ 8q².

Multiply the gap in the inequality by eight. It is
q² + 7(3q − 4m)². The [Coq proof](../../../frame/LocalTurns.v)
checks the formula by induction. For m = 1 use the two small counts.
Otherwise each half fits the interval for m/2. Add twice the formulas
for the halves and four products. At a power-of-two boundary either
choice of m gives the same count.

Here is how [the independent count](bit_tour.py) uses that price.
Write w for the number of dial bits including the side, b for the
number of bits per value, K = 2ᵇ and L = 2^(w−1). Two distinct
departures differing in d places need d neighbour exchanges on the way
out and d−1 on the way back. Each tests the other w−1 bits plus b
more for a real input entry. A padded entry and a hook use no input
test. Call the sum over all prescribed hub exchanges R, including the
ones whose tests will fail. A turn takes 2R + 3 instructions for the
two orders, a direction flip and two side flips.

For a reading with e extra input tests let

    A(e) = sum over 0 ≤ j < b of (b−j) F(w + e + 1 + j).

We test the address, the e inputs, one counter bit and j carry bits.
A carry of length j fits exactly b−j suffixes. Both sides have K possible
star addresses and one bell address. The counter increment tests the
direction and row, then its carry. The final repair tests the side, then
its carry. Thus the total is

    L [2R + 3 + 2(K A(b) + A(0)) + sum_j F(w−b−1+j)] + sum_j F(1+j),

with both sums over the same b indices. All the tests have length at
most 3w. Each of at most nK² + L exchanges costs at most 2w flips,
so this gives the printed O(L(nK² + L)w³) bound. The scratch consists
of the dial, two b-bit words and the same two borrowed bits throughout.
For the reading term in this bound use b ≤ K and b ≤ w, so
Kb²w² ≤ K²w³. The emitted_cost theorem identifies the length of
the actual list with the balanced count for every positive test
length. The empty test uses one gate directly. For the whole-table
version K < 2k and 2^ℓ < 2(n+1), so L(n+2)+1 is less than
8k(n+1)(n+2)+1. Neither count assumes a blank loan.

## Verification

`verify_logspace.py` runs every program as a register program. Each operation gets only the registers and the item it names. The script checks that every `'perm'` operation is a bijection of its register, that one tour step is a single cycle through all L darts, that every register but O returns, and that O gains x_n mod K.

Every row below was verified, and every program makes 0 erasures. In "exhaustive" rows the cases are every instance (x_0 and all n tables) times every starting content of D, C and O, with U = 0 in the additions-only rows. Random rows draw both at random.

| set | n | k | room bits (registers) | operations | erasures | cases checked | mode |
|---|---|---|---|---|---|---|---|
| catalytic | 1 | 2 | 6 (D:4 + C:1 + O:1) | 25 | 0 | 512 | exhaustive |
| catalytic | 2 | 2 | 7 (D:5 + C:1 + O:1) | 65 | 0 | 4,096 | exhaustive |
| catalytic | 3 | 2 | 7 (D:5 + C:1 + O:1) | 81 | 0 | 16,384 | exhaustive |
| catalytic | 4 | 2 | 8 (D:6 + C:1 + O:1) | 193 | 0 | 131,072 | exhaustive |
| catalytic | 5 | 2 | 8 (D:6 + C:1 + O:1) | 225 | 0 | 524,288 | exhaustive |
| catalytic | 6 | 2 | 8 (D:6 + C:1 + O:1) | 257 | 0 | 2,097,152 | exhaustive |
| catalytic | 7 | 2 | 8 (D:6 + C:1 + O:1) | 289 | 0 | 8,388,608 | exhaustive |
| catalytic | 8 | 2 | 9 (D:7 + C:1 + O:1) | 641 | 0 | 67,108,864 | exhaustive |
| additions | 1 | 2 | 10 (D:4 + C:1 + O:1 + U:4) | 33 | 0 | 512 | exhaustive |
| additions | 2 | 2 | 12 (D:5 + C:1 + O:1 + U:5) | 97 | 0 | 4,096 | exhaustive |
| additions | 3 | 2 | 12 (D:5 + C:1 + O:1 + U:5) | 129 | 0 | 16,384 | exhaustive |
| additions | 4 | 2 | 14 (D:6 + C:1 + O:1 + U:6) | 321 | 0 | 131,072 | exhaustive |
| additions | 5 | 2 | 14 (D:6 + C:1 + O:1 + U:6) | 385 | 0 | 524,288 | exhaustive |
| additions | 6 | 2 | 14 (D:6 + C:1 + O:1 + U:6) | 449 | 0 | 2,097,152 | exhaustive |
| additions | 7 | 2 | 14 (D:6 + C:1 + O:1 + U:6) | 513 | 0 | 8,388,608 | exhaustive |
| catalytic | 1 | 3 | 9 (D:5 + C:2 + O:2) | 49 | 0 | 41,472 | exhaustive |
| additions | 1 | 3 | 14 (D:5 + C:2 + O:2 + U:5) | 65 | 0 | 41,472 | exhaustive |
| catalytic | 2 | 3 | 10 (D:6 + C:2 + O:2) | 129 | 0 | 2,239,488 | exhaustive |
| additions | 2 | 3 | 16 (D:6 + C:2 + O:2 + U:6) | 193 | 0 | 2,239,488 | exhaustive |
| catalytic | 3 | 3 | 10 (D:6 + C:2 + O:2) | 161 | 0 | 60,466,176 | exhaustive |
| additions | 3 | 3 | 16 (D:6 + C:2 + O:2 + U:6) | 257 | 0 | 60,466,176 | exhaustive |
| catalytic | 1 | 4 | 9 (D:5 + C:2 + O:2) | 49 | 0 | 524,288 | exhaustive |
| additions | 1 | 4 | 14 (D:5 + C:2 + O:2 + U:5) | 65 | 0 | 524,288 | exhaustive |
| catalytic | 2 | 4 | 10 (D:6 + C:2 + O:2) | 129 | 0 | 268,435,456 | exhaustive |
| additions | 2 | 4 | 16 (D:6 + C:2 + O:2 + U:6) | 193 | 0 | 268,435,456 | exhaustive |
| catalytic | 1 | 5 | 12 (D:6 + C:3 + O:3) | 97 | 0 | 64,000,000 | exhaustive |
| additions | 1 | 5 | 18 (D:6 + C:3 + O:3 + U:6) | 129 | 0 | 64,000,000 | exhaustive |
| catalytic | 1 | 6 | 12 (D:6 + C:3 + O:3) | 97 | 0 | 1,099,136 | zero start, plus (all 279936 instances from zero; all 4096 starts on 200) |
| additions | 1 | 6 | 18 (D:6 + C:3 + O:3 + U:6) | 129 | 0 | 689,536 | zero start, plus (all 279936 instances from zero; all 4096 starts on 100) |
| catalytic | 8 | 2 | 9 (D:7 + C:1 + O:1) | 641 | 0 | 8,000 | random |
| catalytic | 16 | 2 | 10 (D:8 + C:1 + O:1) | 2,305 | 0 | 8,000 | random |
| catalytic | 31 | 2 | 10 (D:8 + C:1 + O:1) | 4,225 | 0 | 8,000 | random |
| catalytic | 64 | 2 | 12 (D:10 + C:1 + O:1) | 33,793 | 0 | 8,000 | random |
| catalytic | 8 | 4 | 12 (D:8 + C:2 + O:2) | 1,281 | 0 | 8,000 | random |
| catalytic | 16 | 4 | 13 (D:9 + C:2 + O:2) | 4,609 | 0 | 8,000 | random |
| catalytic | 8 | 6 | 15 (D:9 + C:3 + O:3) | 2,561 | 0 | 8,000 | random |
| catalytic | 15 | 8 | 15 (D:9 + C:3 + O:3) | 4,353 | 0 | 8,000 | random |
| catalytic | 32 | 8 | 17 (D:11 + C:3 + O:3) | 34,817 | 0 | 8,000 | random |
| catalytic | 8 | 16 | 18 (D:10 + C:4 + O:4) | 5,121 | 0 | 8,000 | random |
| catalytic | 16 | 16 | 19 (D:11 + C:4 + O:4) | 18,433 | 0 | 8,000 | random |
| catalytic | 40 | 13 | 20 (D:12 + C:4 + O:4) | 86,017 | 0 | 512 | random |
| catalytic | 64 | 16 | 21 (D:13 + C:4 + O:4) | 270,337 | 0 | 512 | random |
| catalytic | 8 | 32 | 21 (D:11 + C:5 + O:5) | 10,241 | 0 | 8,000 | random |
| catalytic | 100 | 3 | 15 (D:11 + C:2 + O:2) | 104,449 | 0 | 512 | random |
| catalytic | 128 | 4 | 16 (D:12 + C:2 + O:2) | 266,241 | 0 | 512 | random |
| catalytic | 256 | 2 | 14 (D:12 + C:1 + O:1) | 528,385 | 0 | 512 | random |
| catalytic | 20 | 100 | 28 (D:14 + C:7 + O:7) | 180,225 | 0 | 32 | random |
| additions | 8 | 2 | 16 (D:7 + C:1 + O:1 + U:7) | 1,153 | 0 | 8,000 | random |
| additions | 16 | 2 | 18 (D:8 + C:1 + O:1 + U:8) | 4,353 | 0 | 8,000 | random |
| additions | 31 | 2 | 18 (D:8 + C:1 + O:1 + U:8) | 8,193 | 0 | 8,000 | random |
| additions | 64 | 2 | 22 (D:10 + C:1 + O:1 + U:10) | 66,561 | 0 | 8,000 | random |
| additions | 8 | 4 | 20 (D:8 + C:2 + O:2 + U:8) | 2,305 | 0 | 8,000 | random |
| additions | 16 | 4 | 22 (D:9 + C:2 + O:2 + U:9) | 8,705 | 0 | 8,000 | random |
| additions | 8 | 6 | 24 (D:9 + C:3 + O:3 + U:9) | 4,609 | 0 | 8,000 | random |
| additions | 15 | 8 | 24 (D:9 + C:3 + O:3 + U:9) | 8,193 | 0 | 8,000 | random |
| additions | 32 | 8 | 28 (D:11 + C:3 + O:3 + U:11) | 67,585 | 0 | 8,000 | random |
| additions | 8 | 16 | 28 (D:10 + C:4 + O:4 + U:10) | 9,217 | 0 | 8,000 | random |
| additions | 16 | 16 | 30 (D:11 + C:4 + O:4 + U:11) | 34,817 | 0 | 8,000 | random |
| additions | 40 | 13 | 32 (D:12 + C:4 + O:4 + U:12) | 167,937 | 0 | 512 | random |
| additions | 64 | 16 | 34 (D:13 + C:4 + O:4 + U:13) | 532,481 | 0 | 512 | random |
| additions | 8 | 32 | 32 (D:11 + C:5 + O:5 + U:11) | 18,433 | 0 | 8,000 | random |
| additions | 100 | 3 | 26 (D:11 + C:2 + O:2 + U:11) | 206,849 | 0 | 512 | random |
| additions | 128 | 4 | 28 (D:12 + C:2 + O:2 + U:12) | 528,385 | 0 | 512 | random |
| additions | 256 | 2 | 26 (D:12 + C:1 + O:1 + U:12) | 1,052,673 | 0 | 512 | random |
| additions | 20 | 100 | 42 (D:14 + C:7 + O:7 + U:14) | 344,065 | 0 | 32 | random |

Negative controls, all rejected: deleting an operation at 10%, 50% and 90% of the program, walking L − 1 steps, leaving out the final O += φ, making the counter one bit wider (so it isn't modulo K), starting U dirty in the additions-only program, walking half the tour from zero over all instances with n = 2 and k = 3, and a `'perm'` operation made non-injective, which the bijectivity check catches. An addition that reads its own target is refused when the program is built. As a sanity check, leaving out O += φ is invisible from the zero start: φ = 0 there. JSON records are in `results_logspace_*.json`.

## Against the other zero-erasure methods

From `logspace_table.py`. Reversible pebbling's least room is b·⌈log₂(n+1)⌉ bits, at any running time (its times are in `tables.md`). The one-bit algebraic counts are from `onebit.py`.

| n | k | b | tour, catalytic set: bits / ops | tour, additions only: bits / ops | reversible pebbling: least bits | one-bit algebra: bits / ops |
|---|---|---|---|---|---|---|
| 8 | 2 | 1 | 9 / 641 | 16 / 1,153 | 4 | 3 / 295 |
| 64 | 2 | 1 | 12 / 33,793 | 22 / 66,561 | 7 | 3 / 20,629 |
| 1,024 | 2 | 1 | 16 / 8,404,993 | 30 / 1.68e+07 | 11 | 3 / 5,493,989 |
| 65,536 | 2 | 1 | 22 / 3.44e+10 | 42 / 6.87e+10 | 17 | 3 / 2.28e+10 |
| 1,048,576 | 2 | 1 | 26 / 8.80e+12 | 50 / 1.76e+13 | 21 | 3 / 5.86e+12 |
| 8 | 4 | 2 | 12 / 1,281 | 20 / 2,305 | 8 | 3 / 139,808 |
| 64 | 4 | 2 | 15 / 67,585 | 26 / 133,121 | 14 | 3 / 5.73e+08 |
| 1,024 | 4 | 2 | 19 / 1.68e+07 | 34 / 3.36e+07 | 22 | 3 / 3.75e+13 |
| 65,536 | 4 | 2 | 25 / 6.87e+10 | 46 / 1.37e+11 | 34 | 3 / 6.30e+20 |
| 1,048,576 | 4 | 2 | 29 / 1.76e+13 | 54 / 3.52e+13 | 42 | 3 / 4.13e+25 |
| 8 | 16 | 4 | 18 / 5,121 | 28 / 9,217 | 16 | 5 / ~n^6 |
| 64 | 16 | 4 | 21 / 270,337 | 34 / 532,481 | 28 | 5 / ~n^6 |
| 1,024 | 16 | 4 | 25 / 6.72e+07 | 42 / 1.34e+08 | 44 | 5 / ~n^6 |
| 65,536 | 16 | 4 | 31 / 2.75e+11 | 54 / 5.50e+11 | 68 | 5 / ~n^6 |
| 1,048,576 | 16 | 4 | 35 / 7.04e+13 | 62 / 1.41e+14 | 84 | 5 / ~n^6 |
| 8 | 256 | 8 | 30 / 81,921 | 44 / 147,457 | 32 | 9 / ~n^10 |
| 64 | 256 | 8 | 33 / 4,325,377 | 50 / 8,519,681 | 56 | 9 / ~n^10 |
| 1,024 | 256 | 8 | 37 / 1.08e+09 | 58 / 2.15e+09 | 88 | 9 / ~n^10 |
| 65,536 | 256 | 8 | 43 / 4.40e+12 | 70 / 8.80e+12 | 136 | 9 / ~n^10 |
| 1,048,576 | 256 | 8 | 47 / 1.13e+15 | 78 / 2.25e+15 | 168 | 9 / ~n^10 |

Least n at which the tour uses fewer bits than reversible pebbling's least room, b * ceil(log2(n+1)):
- b = 2: catalytic set n >= 2^8; additions only never
- b = 3: catalytic set n >= 2^5; additions only n >= 2^16
- b = 4: catalytic set n >= 2^4; additions only n >= 2^10
- b = 5: catalytic set n >= 2^4; additions only n >= 2^8
- b = 6: catalytic set n >= 2^4; additions only n >= 2^7
- b = 8: catalytic set n >= 2^3; additions only n >= 2^6
- b = 10: catalytic set n >= 2^3; additions only n >= 2^5
- b = 16: catalytic set n >= 2^3; additions only n >= 2^4
- b = 20: catalytic set n >= 2^3; additions only n >= 2^4

For one-bit values Ben-Or and Cleve's three bits stay best. In the catalytic set the tour takes less room than every zero-erasure pebble play from n = 256 for k = 4, from n = 32 for k = 8 and from n = 16 for k = 16. The margin grows like b·log n / (3b + log n). In the additions-only set the crossovers come later, at n = 2^10 for k = 16, and never for k ≤ 4. Both pebbling's bits and the tour's include the register that ends up holding x_n. The tour's time stays polynomial, O(n²k), where the one-bit algebra's time is about n^(2+b).

## What this proves, and what it doesn't settle

1. **The open question is settled positively** in the chain study's model (fixed reads, whole-table items, room counted in register bits): O(log k + log n) bits, O(n²k) operations, zero erasures. In the catalytic set it is also fully catalytic. The slower additions-only program also restores arbitrary borrowed contents.
2. **Tight for wide values.** The output register alone needs b bits. When k ≥ n^ε, b ≥ ε·log₂ n and 3b + ℓ + 2 ≤ (3 + 1/ε)·b + 3. So the room is optimal up to a constant factor there.
3. **Algebra wasn't needed.** The algebraic programs pay 4 to the power of a formula's depth. The chain's composition formula used in [README.md](README.md) has depth log₂ n times the depth of composing two functions of b-bit values, and that is where their n^(2+b) comes from. The tour never builds a formula. It uses reversibility of a different kind: the successor map of an Euler tour is a permutation even though f_j isn't. It pays with time proportional to the number of configurations, (n+1)·k, instead of the chain's length n. That is exactly the "exponentially many steps" the book mentions for Lange, McKenzie and Tapp. For a chain, exponential in the space log(nk) is polynomial in n and k.
4. **The regime of Bennett and of Frank and Ammer is untouched.** Time poly(n, k) lets the walk scan all k values for preimages. If time must be polynomial in n and b = log k, the tour costs about 2^b. Nothing here bears on whether Θ(b·log n) bits, as pebbling uses, are then necessary.
5. **No blank is necessary for additions.** The seven-addition exchange above gives a fixed schedule with the same room as the permutation program. Whether the quadratic dependence on chain length can be retained this way remains separate.
6. **One input bit per instruction.** The [construction in both editions](../../../../monograph/chain_tour.tex) implements the same step with two extra borrowed bits. [bit_tour.py](bit_tour.py) emits the fixed bit addresses. It breaks the turn at every fork into a sequence of exchanges with one hub. Only the equality test on a single entry controls each exchange. For the reverse walk run the exchanges in the opposite order. In all, with w = b + ℓ + 2, the cost is O(L(nK² + L)w³) bit instructions and 3b + ℓ + 4 working bits. The addresses of the program itself are counted separately. Each gate flips one bit according to either one input bit or at most two other working bits.

   The [test](../../../../tests/test_bit_tour.py) checks gate addresses and counts, compares the intermediate walk with the original table permutations and checks the entire returned word, including each input and loan. Run it from the repository root with `python -m pytest -q tests/test_bit_tour.py`. Each lane of the packed interpreter executes the same instructions on a different start. The counts below are per start, independent of interpreter speed.

   | n | k | bits | gates | input and work starts |
   |---|---|---|---|---|
   | 1 | 2 | 8 | 13,625 | 2,048, exhaustive |
   | 2 | 2 | 9 | 98,705 | 16,384, exhaustive |
   | 1 | 3 | 11 | 260,121 | 2,048 |
   | 3 | 3 | 12 | 1,830,057 | 4,096 |
   | 3 | 5 | 15 | 23,799,647 | 32,768 |

   For k > 2 every work start is paired with one seeded input. Removing the final correction spoils the answer in reverse on a zero table. [ChainTour.v](../../../frame/ChainTour.v) verifies both directions given inverse turns, the affine update on arbitrary event words, the two readings for any cut of the specified bell sequence, and the three-bit conjunction and its cost. Deriving that event sequence from every chain and linking the gate generator to it are still formal proof obligations.

7. **Lower bounds: a barrier.** Consider the decision version, one output bit, with each operation reading one bit of one item (bit reads).
   - (a) *Constant room in polynomial time is exactly non-uniform NC¹.* One way: a formula of depth d over input bits becomes a program on three one-bit registers of about 4^d operations, by Ben-Or and Cleve's identity as implemented in `../regprog.py`. The other way: a program with c = O(1) bits and T operations composes T maps of a 2^c-element set, each chosen by one input bit, and composing them along a balanced tree gives a formula of depth O(log T).
   - (b) *The chain with k = n is hard for deterministic logspace under projections.* Take a logspace machine on inputs of length N, with k = poly(N) configurations and all f_i equal to its step map. Each bit of an entry f(c) depends on the one input bit under the head in c. Halting configurations are fixed points, acceptance is one fixed bit of the configuration, and n = k steps suffice.
   - So a proof that the decision chain needs room growing without bound in polynomial time would show, by (a), that it is not in non-uniform NC¹. By (b), every logspace problem would then fall outside it too. Whether logspace is contained in NC¹ is a well-known open problem. Whole-table reads contain bit reads, so a lower bound there implies one for bit reads and meets the same barrier.
   - Without such a separation, the only bounds are trivial. The room is at least b with a whole output register, and the operations number at least n + 1, since every table must be read. Between those and O(log k + log n) bits with O(n²k) operations, the exact trade-off is open. So is whether O(log k) bits suffice in time poly(n, k) when k = n^(o(1)) and k isn't fixed. Fixed k is handled by the one-bit method's b + 1 bits.

## Sources read for this note

- Ryan Williams, *Space-Efficient Reversible Simulations*, manuscript dated 22 September 2000, https://people.csail.mit.edu/rrw/spacesim9_22.pdf. I read the abstract, the introduction and §3: the statement TISP[T, S] ⊆ rTISP[2^O(S), S] attributed to Lange, McKenzie and Tapp, and the depth-first-search description of their simulation, "the running time is bounded by the number of possible configurations".
- Lange, McKenzie and Tapp, *Reversible space equals deterministic space*, J. Comput. System Sci. 60 (2000) 354–367: **not read**. The publisher's page was not accessible. Everything I say about it comes through Williams's account and the book's bibliography entry. The construction and proof above are self-contained and don't depend on it.
- From this repository: [../README.md](../README.md), [README.md](README.md), `chainprog.py`, `onebit.py`, `verify_chains.py`, `cm_params.py`, `tables.md`, and the book passage in `monograph/monograph.tex` beginning "Here's a trick of that kind I could actually measure", with the paragraph after it. Ben-Or and Cleve's identity is used only as implemented and verified in `../regprog.py`. NC¹ and logspace appear only through the self-contained arguments in item 7.

## Reproduce

From this directory:

```sh
python3 verify_logspace.py exhaustive   # about 35 minutes on one core; results_logspace_exhaustive.json
python3 verify_logspace.py random       # results_logspace_random.json
python3 verify_logspace.py neg          # negative controls; results_logspace_neg.json
python3 logspace_table.py [measured]    # checks the cost formulas, prints the comparison table
                                        # (with 'measured': also the table of verified runs)
```

`logspace.py` holds the generator (`gen(n, k, model)` with model `'general'`, `'strict'` or `'dirty'`), the tour permutations (`level_pi`, `merged_pi`), the verifier (`run`, `verify`, `check_perm_ops`) and `check_single_cycle`.


For the borrowed-counter program, run `python -m pytest -q tests/test_borrow_counter.py` at the repository root. The tests cover all 24 permutations of four settings and all 32 joint dial and counter starts, then 46,080 chain runs over (n,k) = (1,2), (2,2), (1,3), including every input table, initial value, counter, dial and output. Dropping the last repair can preserve D while changing C. The earlier timing tables describe the two original programs.
