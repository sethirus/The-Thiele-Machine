# Does algebra escape the chain law?

The book's chain law fixes what pennies can do on a line. With S slots and M marks, the farthest square reachable is 2^S − 1 + M·2^(S−2). So at a fixed room, a long enough chain forces marks, and their number grows in step with the chain's length. The tree study next door shows algebra beating pennies on trees. Trees are shallow. A chain is as deep as it is long, so it is the harder test.

## The setting

A chain of length n starts from an input value x_0 among k values, b = ⌈log₂ k⌉ bits. Each step applies a read-only table: x_(i+1) = f_i(x_i). The output x_n is added into an output register. The cost model is the one in [the tree study](../README.md): one operation updates one register from at most two others and one input item (x_0 or one whole table f_i), additions are reversible, and wiping a register is the only erasure. The algebraic programs are catalytic: their registers start with anything and end as they started. A penny slot holds one value, so S slots are S·b register bits.

## How algebra does it

For a fixed k, running the whole chain is composing n functions from k values to k values. Those functions form a finite set closed under composition, so the composition can be done along a balanced tree of depth log₂ n (Barrington; this is why fixed-width iterated products are shallow). Ben-Or and Cleve's identity then evaluates that tree with a constant number of registers and no erasures.

- **Whole-function registers.** For k = 2 write f(x) = a + bx. Composing gives (a_g + b_g·a_f, b_g·b_f), which is bilinear plus linear over GF(2), so three 2-bit registers do it: 6 bits in (14·4^j + 10)/3 operations for n = 2^j. That's about 4.67·n². For general k use the k×k 0/1 matrix of the function, whose product is exactly bilinear: 3k² + b bits, same operation counts.
- **One-bit registers.** Each bit of the answer is a formula in the tables' entries, and Ben-Or and Cleve works bit by bit. For k = 2, three one-bit registers suffice, in operation counts tending to (16/3)·n²: 15, 69, 295, 1,229, 5,055, 20,629, 83,735 and 338,589 for n = 2 to 256. For general k the program uses b + 1 bits when b ≥ 2 (the output bits act as each other's catalysts), and about c_k·n^(2 + log₂ k) operations, with c = 32/7, 144/11 and 512/15 for k = 2, 3, 4.
- **Running along the chain directly** takes time exponential in n: two one-bit registers in 3·2^n − 2 operations for k = 2.

Every program here makes no erasures. Each is checked by running it: exhaustively over all tables, all inputs and all starting register contents for short chains (up to 16.8 million cases), at random for longer ones, and deliberately broken programs are rejected. The constructions are Ben-Or and Cleve's (SIAM J. Comput. 21, 1992) and Cook and Mertz's applied to the chain's composition formula. What is new here is the exact counts set beside the chain law, the b + 1-bit construction with its cost, and the comparison below.

## Against pennies at the same register bits

With k = 2, one bit a value. Algebra makes no erasures in every row.

| n | algebra, 3 bits: operations | pennies, 3 bits: marks to reach / moves | algebra, 6 bits: operations | pennies, 6 bits: marks to reach / moves |
|---|---|---|---|---|
| 8 | 295 | 1 / 13 | 302 | 0 / 10 |
| 64 | 20,629 | 29 / 125 | 19,118 | 1 / 230 |
| 256 | 338,589 | 125 / 509 | 305,838 | 13 / 1,080 |
| 2^20 | 5.9·10^12 | 524,285 / 2.1·10^6 | 5.1·10^12 | 65,533 / 4.7·10^6 |

Cleaning up instead of reaching costs pennies one or two more marks in these rows. With two-bit values (k = 3 or 4) and 3 bits of room, a penny game holds only one slot and can't get past the first square with any number of marks, while the one-bit program computes the whole chain with no erasures (5.6·10^9 operations for k = 3 and 1.5·10^11 for k = 4 at n = 256). The penny numbers come from the book's price-list theorem, which agrees with an independent search and with Appendix A's recipe on all 320 cases with at most 5 slots, 16 squares and 3 marks.

## What it comes to

1. **Yes, algebra escapes the chain law.** For any fixed number of values, a chain of any length is computed with no erasures in a room that doesn't grow with the chain: 3 bits for one-bit values, b + 1 bits for wider ones. Pennies in that room need marks growing in step with n.
2. **The price is time, and the exponent grows with the width of a value.** The one-bit method takes about n^(2 + b) operations against roughly 2n moves for pennies with free marks. Whole-function registers bring the time down to about n² but need 3k² + b bits, which beats the least penny room only once log₂ n is more than about 3k²/b: from n = 64 for k = 2, n = 2^14 for k = 3, n = 2^25 for k = 4.
3. **So the trade is not room against erasures but time exponent against value width.** For narrow values forgetting is free at polynomial cost. When values are as wide as log n bits, which is what a general computation's working state looks like, the one-bit method's time becomes n^(log n) and stops being polynomial. That is exactly where Buhrman, Tromp and Vitányi's question lives: whether any computation can forget nothing with nearly linear time and room at once.

## Smallest rooms, exactly

- **One register is impossible** for any n ≥ 1. A lone register only accumulates functions of single input items, and x_1 already contains the cross term (f_1(0) + f_1(1))·x_0.
- **Two one-bit registers** run programs over the affine maps of a 2-bit space, a group isomorphic to S4, since any function of one bit is affine. Exact searches give the shortest programs: 4 operations for one step of the k = 2 chain, and 1, 4 and 8 for the AND of 1, 2 and 3 bits, with more than 10 for 4 bits (at most 18). The AND of n bits is a special case of the chain, so these are lower bounds for it. Two bits do **not** force exponential time. The block construction below settles that question. A polynomial bound at two bits remains open here.
- **Answered in [logspace.md](logspace.md):** a program with fixed reads can use O(log k + log n) bits, time polynomial in n and k, and no erasures, all at once, by walking the chain's configuration tree as Lange, McKenzie and Tapp's simulation does. The time is exponential in the width b = log k of a value, so this says nothing about the regime where Bennett's schedule is conjectured optimal.

## Two borrowed bits and subexponential time

A chain on binary values has four possible tables at each link. The whole stretch acts by A XOR (B AND x). Its B is the product of the individual slopes, where each slope is the XOR of the two entries. Knowing whether a difference survives through the stretch is cheaper than carrying an arbitrary table in a third bit.

[Both editions](../../../../monograph/binary_chain.tex) give the construction. [BinaryChain.lean](BinaryChain.lean) proves the following for the **actual gate list**. Instructions are fixed before the data arrive. The two bits include the target, and the read-only tables and instruction list are separate. The Python compiler's stack is outside this register count.

* `one_impossible` excludes one bit even if a toggle can consult the whole list of tables or the input bit separately. It is enough to test a pass-through chain and an all-zero chain.
* `turns` implements a rotation of the three nonzero pairs exactly when B is one. Conjugation by a reflection reverses that rotation. The construction uses the permutation group of the four bit pairs, with translations and linear maps acting separately. It makes no priority claim for this group-program technique.
* `computes` returns the other bit and toggles the chosen target by the true final answer, for arbitrary starts. `uniform` bounds the number of gates by (6h+1)·2^h when h(h+1) ≥ 2n. Use the least such h. The direct method takes 3·2^n−2.
* `bits` replaces the slope gate by two gates, each controlled by one table entry. `subexp` proves that for every positive integer k, once 2n > 10k(10k+1) this needs at most 2^⌊n/k⌋ single-entry instructions. Neither result bounds the time for general tables with more than two possible **values**.

| Links | Direct, table reads | Blocks, table reads | Blocks, single entries |
|---:|---:|---:|---:|
| 3 | 22 | 31 | 53 |
| 6 | 190 | 103 | 181 |
| 10 | 3,070 | 295 | 525 |
| 32 | 12,884,901,886 | 9,031 | 15,693 |
| 64 | 55,340,232,221,128,654,846 | 115,719 | 206,861 |

These columns count all instructions, including any without an input read. For a nonempty block of length m each turn takes 2^(m+1)−2 slope gates. The constant term takes 2^(m+1)−3 gates, of which 2^m−2 consult a slope. Empty stretches use two unconditional additions per turn. [The generator](blocks.py) emits both variants. [Tests](../../../../tests/test_chain_blocks.py) compose the raw tables independently, check all assignments up through nine links, then run longer examples on batches of 256 assignments, including backwards execution. The bound comes from the proof. The table compares these programs without claiming optimality.

From the repository root run
`python3 -c 'from scripts.check_closure import ROOT, replay_binary_chain; print(replay_binary_chain(ROOT))'`.

## Reproduce

From this directory:

```sh
python3 verify_chains.py      # whole-function and direct programs, negative controls
python3 verify_onebit.py      # one-bit programs for k = 2, 3, 4
python3 verify_onebit_b3.py   # one-bit programs for k = 5, 6, 8
python3 pebble_regcheck.py    # penny plays run as register programs
python3 analysis.py           # writes tables.md
g++ -O2 -o s4mitm s4mitm.cpp  # exact two-register searches (s4_results.txt)
```

`strip.py` implements the price-list theorem, an independent search and Appendix A's recipe; `cm_params.py` gives Cook and Mertz's parameters for wider values. `results_*.json` and `log_*.txt` hold the recorded runs.
