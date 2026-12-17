# Does algebra escape the pebble law on erasure?

The tree clocks measure what forgetting costs when values move as pennies. A value sits in a slot, or it doesn't. Cook and Mertz's tree evaluation works differently. It adds values into registers that already hold something, and it cancels the leftovers by algebra. This directory measures, on the same trees, how many erasures each method needs at a given number of register bits, and how many operations it takes.

## The setting

The tree is complete and binary, of height h, as in [the tree clocks](../tree-clock.md). Every value is one bit. Each inner node has its own table from two bits to one, and the tables and leaves are read-only input. A leaf reaches a register only by an operation.

One operation updates one register from at most two others or one input.

- `R_t ← R_t + g(R_a, R_b, inputs)` with t different from a and b, or `R_t ← αR_t` with α nonzero. These are bijections, so they are reversible.
- `R_t ← 0` wipes a register. It erases one bit and is the only irreversible operation.

A penny play becomes a register program directly. Its registers start at zero and end at zero, except the root's. The algebraic programs are catalytic. Their registers start with anything, end exactly as they started, and the output register gains the root's value. That guarantee is stronger.

The budget B counts register bits. The program counter is counted separately.

## The programs

- **Pebbling with marks.** `pebble_marks.cpp` is an exact search over boards, up to swapping children, and marks spent. It finds the fewest moves to a clean finish with at most e marks, and each play it finds is run as a register program. With no marks it gives 5, 17, 53, 155 and 429, the clean times of the tree clocks. With marks it reproduces the book's reach times (241, 183, 167 and 190, 168, 156, 144).
- **Ben-Or and Cleve over GF(2).** Write a node's table as f = a + bx + cy + dxy. To add f(L, R) to R_t, use R_a for the left child and R_b for the right. Add a polynomial q0 of R_a and R_b to R_t, add L to R_a, add q1, add R to R_b, add q2, take L back out of R_a, add q3, and take R back out of R_b. With q0 = dxy + bx + a, q1 = dxy + bx + cy, q2 = dxy + cy and q3 = dxy, every term in the starting contents cancels and R_t gains exactly a + bL + cR + dLR. Each child is computed the same way, with the other two registers as its catalysts. Three one-bit registers serve every height, in (7·4^h − 4)/3 operations. The construction is from Ben-Or and Cleve (SIAM J. Comput. 21, 1992). What is new here is the count set beside the pebbling plays.
- **Cook and Mertz over GF(4).** Three registers of two bits each. As written in their Lemma 14 the program takes 3(2t + 5) operations, 31,101 at height five. A variant without the scaling steps takes (8·6^h − 3)/5, which is 12,441 at height five. With one-bit values every table is quadratic, so Ben-Or and Cleve is faster here. Cook and Mertz pays off for larger values.
- **Hybrid.** Ben-Or and Cleve on the top levels. Below them each subtree is reached by a penny play, copied into the catalytic register and reversed, in W clean slots, for 3 + W bits in all.

## Results

Operations, with erasures in brackets. Every algebraic and hybrid program makes no erasures. The short calls column uses three borrowed bits. The hybrid column gives a particular schedule at each listed budget. It may be slower than a schedule that fits a smaller budget.

| h | B | pebbling, fastest | pebbling, fewest erasures | reversible pebbling | Ben-Or–Cleve | Short calls | Cook–Mertz | hybrid |
|---|---|---|---|---|---|---|---|---|
| 2 | 3 | impossible | impossible | impossible | 36 | 32 | doesn't fit | – |
| 2 | 4 | 13 (2) | 15 (1) | impossible | 36 | 32 | doesn't fit | – |
| 2 | 5 | 13 (1) | 17 (0) | 17 | 36 | 32 | doesn't fit | – |
| 3 | 3–4 | impossible | impossible | impossible | 148 | 108 | doesn't fit | – |
| 3 | 5 | 29 (4) | 41 (1) | impossible | 148 | 108 | doesn't fit | – |
| 3 | 6 | 29 (4) | 53 (0) | 53 | 148 | 108 | 345 | 132 |
| 4 | 3–5 | impossible | impossible | impossible | 596 | 356 | doesn't fit | – |
| 4 | 6 | 61 (10) | 115 (1) | impossible | 596 | 356 | 2,073 | 532 |
| 4 | 7 | 61 (7) | 155 (0) | 155 | 596 | 356 | 2,073 | 356 |
| 5 | 3–5 | impossible | impossible | impossible | 2,388 | 1,156 | doesn't fit | – |
| 5 | 6 | impossible | impossible | impossible | 2,388 | 1,156 | 12,441 | 2,132 |
| 5 | 7 | 125 (18) | 271 (3) | impossible | 2,388 | 1,156 | 12,441 | 1,428 |
| 5 | 8 | 125 (14) | 429 (0) | 429 | 2,388 | 1,156 | 12,441 | 964 |

The least room for pebbling with free erasures is h + 2. The least room for reversible pebbling is the least clean room of the tree clocks, 5, 6, 7 and 8 for h = 2 to 5. The full trade-off at the least rooms, as erasures:operations:

- h = 4, 6 slots: 1:115, 2:99, 3:83, 4:79, 5:75, 6:71, 7:67, 8:65, 9:63, 10:61.
- h = 5, 7 slots: 3:271, 4:213, 5:197, 6:181, 7:169, 8:159, down to 18:125.

## What this shows

1. **Below every pebbling room, algebra computes with no erasures.** Ben-Or and Cleve uses three bits at every height. No penny play works there with any number of marks. For heights two through five the reach search at h + 1 places also fails with 7, 15, 31 and 40 marks respectively.
2. **Between h + 2 and the least reversible room, algebra beats pebbling on erasures at any running time.** At (h, B) = (2, 4), (3, 5), (4, 6) and (5, 7) every penny play needs at least 1, 1, 1 and 3 erasures, however long it runs, and the algebraic programs need none. That lower bound comes from the exhaustive search, so it is a machine proof within this model. The price is time: 1,428 operations at height five and seven bits, against 271 for the three-erasure play and 125 for the fastest.
3. **Where reversible pebbling fits, it wins on time.** At height five and eight bits it takes 429 operations with no erasures, against 964 for the hybrid, 1,156 with short calls and 2,388 for Ben-Or and Cleve. The ratio of Ben-Or and Cleve to reversible pebbling at least room grows: 2.1, 2.8, 3.8, 5.6.

Three borrowed bits suffice even when a pebble play would need more blank bits and paid erasures. For h at least two this comparison concerns the outputs, space and allowed instructions. The programs can use a table on arguments that are still mixed with the borrowed data. A pebble can use the table only on the actual child values. The instruction stream and program counter remain separate from the three data bits.

## How much can a different schedule save?

[The circle argument](../../../monograph/tree_calls.tex) counts one input
per read. A table is one input. At a single fork the minimum is eight,
even allowing each read to permute the whole register file arbitrarily.
At height h the same lower bound applied recursively is sharp **when
every child is called in full**. [Calls.lean](Calls.lean) checks the
permutation argument, weighted count, closed form, and restoration for
the three-register construction. In the lower bound set each fork's
table to the product of its two arguments and a private bit. This
restricts the problem to conjunction on one independent bit per vertex.
The upper bound has to work on every table.

| Height | Lower bound allowing interleaving | Minimum with whole calls |
| ---: | ---: | ---: |
| 1 | 8 | 8 |
| 2 | 21 | 36 |
| 3 | 45 | 148 |
| 4 | 93 | 596 |
| 5 | 189 | 2,388 |

To reproduce from the repository root, run
`python3 -c 'from scripts.check_closure import ROOT, replay_calls; print(replay_calls(ROOT))'`.
The executable check gives each operation access to just its permitted
inputs. It also runs all 524,288 combinations of data and borrowed
registers at height two. Three blank registers at a single fork need
only five moves by direct loading, lookup and unloading. This example
shows why the lower bound needs the guarantee on all starts.

[A stronger counting bound](three_reads.md) applies to the three borrowed bits with Boolean target updates. Even with interleaving, a tree with n vertices needs at least 4n − 4 operations. The whole-call upper bounds above still apply.

## What if a child leaves work behind?

The answer to the whole-call question changes at every height from two on. In a short call we add the result to the first bit, preserve the second, and add the right child's value to the third. At height zero just add the leaf. At a fork the four table reads are the same as before. Use the following calls after them. The words in parentheses name wires in order. No move is spent exchanging wires.

| After read | Full program | Short program |
|---|---|---|
| 1 | short left (x,y,t) | short left (x,y,t) |
| 2 | short right (y,x,t) | full right (y,x,t) |
| 3 | short left (x,y,t) | short left (x,y,t) |
| 4 | short right (y,x,t) | stop |

The extra toggles land on t, which no table read uses as an argument. Each pair cancels because its extra is a function only of the input. Thus the parent sees both intended arguments at every read. The single full right call in the short program keeps the target free of an unmatched toggle. This proves both promises recursively for every table and every initial triple. [Carry.lean](Carry.lean) checks the code, the register contents, the count and the growth bound. [carry.py](carry.py) emits the updates in the same format as the earlier schedules.

Write C and P for the two lengths. Starting with (1,1), the next pair is (4+4P,4+2P+C). The full lengths satisfy C(h+2) = 2C(h+1) + 4C(h) + 12. Set z = 1+√5. Both 5C(h)+12 and z^h satisfy the homogeneous recurrence with coefficients 2 and 4. Comparison at zero and one bounds 5C(h)+12 between 13 and 18 times z^h at every height. This improves the exponential base of the displayed construction from 4 to 1+√5. It establishes no priority or unrestricted minimum. For example the minimum at height two is between 24 and 32.

## Checking the other schedules

[Four.lean](Four.lean) verifies the fork calculation in the field with four elements. Let w² = w+1. In the version using explicit scaling, a child value l takes a borrowed bit pair x to w x + w² l. After three rounds the pair returns to x. In the version without scaling, add the child with coefficients w, 1, w² in that order and multiply the argument inside the table read by w, w², 1 respectively. This gives precisely the same three arguments. Their sum is l, and the sum of the three products for the two children is lr. The constant term occurs three times, which is once in this field. Consequently every table a+bx+cy+dxy adds the desired scaled answer for any starting contents. Induction from the direct leaf addition now gives the result. The six recursive calls incur 15 or 3 further operations per fork. The lengths at height h are 4·6^h−3 and (8·6^h−3)/5.

In a pebble schedule give each occupied site its own bit, initialized to zero before placement. A legal placement adds its actual value. On a free lift the same calculation cancels it. A paid lift sets the bit to zero once. These three cases preserve the stated invariant after each move. The hybrid uses an unmarked visit of length r in W blank bits at a cut, toggles a borrowed output from the root and reverses the visit. That gives the full-call guarantee in 2r+1 operations. Every level above the cut replaces a length t by 4t+4. The W blank bits are reusable at every call. All comparison counts include the terminal program counter position when quoting counter widths.

## What remains open

- The unrestricted three-bit minimum above height one remains open here. The Cook–Mertz and hybrid counts are also upper bounds.
- Trees are formulas. Ben-Or and Cleve's time grows as 4 to the depth, so evaluated directly a deep computation costs exponential time. [Chains](chains/README.md) show how far that goes: with a fixed number of values a chain of any length is still shallow once rewritten as a composition, and algebra beats the chain law there too, at a time exponent that grows with the width of a value. Whether every computation can forget nothing with almost linear time and space at once is still Buhrman, Tromp and Vitányi's open problem.
- The control is counted, not charged. Ben-Or and Cleve's program counter takes 6, 8, 10 and 12 bits for h = 2 to 5. The natural recursive control resets a phase counter on entering each child, 340 times at height five. Every one of those resets overwrites the same finished value, so it erases no information, as `control.py` checks. Counters that wrap round avoid even the assignments. Registers plus program counter at height five come to 15 bits for Ben-Or and Cleve, 17 for reversible pebbling and 14 to 16 for pebbling with marks.

## Reproduce

From this directory, in about six minutes:

```sh
g++ -O2 -o pebble_marks pebble_marks.cpp
python3 verify_all.py
python3 verify_hybrid.py
python3 table.py
```

`verify_all.py` checks Ben-Or and Cleve and Cook and Mertz on every instance and every starting register content at height two (524,288 and 4,194,304 cases), and on random cases at heights three to five. It runs every penny play as a register program and confirms that deliberately broken programs are rejected. `out/` holds the play files, the log of the search below h + 2, and the table.
