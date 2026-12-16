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

Operations, with erasures in brackets. Every algebraic and hybrid program makes no erasures.

| h | B | pebbling, fastest | pebbling, fewest erasures | reversible pebbling | Ben-Or–Cleve | Cook–Mertz | hybrid |
|---|---|---|---|---|---|---|---|
| 2 | 3 | impossible | impossible | impossible | **36** | doesn't fit | – |
| 2 | 4 | 13 (2) | 15 (1) | impossible | 36 | doesn't fit | – |
| 2 | 5 | 13 (1) | 17 (0) | 17 | 36 | doesn't fit | – |
| 3 | 3–4 | impossible | impossible | impossible | **148** | doesn't fit | – |
| 3 | 5 | 29 (4) | 41 (1) | impossible | 148 | doesn't fit | – |
| 3 | 6 | 29 (4) | 53 (0) | 53 | 148 | 345 | 132 |
| 4 | 3–5 | impossible | impossible | impossible | **596** | doesn't fit | – |
| 4 | 6 | 61 (10) | 115 (1) | impossible | 596 | 2,073 | **532** |
| 4 | 7 | 61 (7) | 155 (0) | 155 | 596 | 2,073 | 356 |
| 5 | 3–5 | impossible | impossible | impossible | **2,388** | doesn't fit | – |
| 5 | 6 | impossible | impossible | impossible | 2,388 | 12,441 | **2,132** |
| 5 | 7 | 125 (18) | 271 (3) | impossible | 2,388 | 12,441 | **1,428** |
| 5 | 8 | 125 (14) | 429 (0) | 429 | 2,388 | 12,441 | 964 |

The least room for pebbling with free erasures is h + 2. The least room for reversible pebbling is the least clean room of the tree clocks, 5, 6, 7 and 8 for h = 2 to 5. The full trade-off at the least rooms, as erasures:operations:

- h = 4, 6 slots: 1:115, 2:99, 3:83, 4:79, 5:75, 6:71, 7:67, 8:65, 9:63, 10:61.
- h = 5, 7 slots: 3:271, 4:213, 5:197, 6:181, 7:169, 8:159, down to 18:125.

## What this shows

1. **Below every pebbling room, algebra computes with no erasures.** Ben-Or and Cleve uses three bits at every height. No penny play works there with any number of marks. The exhaustive search confirms this up to height five with up to 40 marks.
2. **Between h + 2 and the least reversible room, algebra beats pebbling on erasures at any running time.** At (h, B) = (2, 4), (3, 5), (4, 6) and (5, 7) every penny play needs at least 1, 1, 1 and 3 erasures, however long it runs, and the algebraic programs need none. That lower bound comes from the exhaustive search, so it is a machine proof within this model. The price is time: 1,428 operations at height five and seven bits, against 271 for the three-erasure play and 125 for the fastest.
3. **Where reversible pebbling fits, it wins on time.** At height five and eight bits it takes 429 operations with no erasures, against 964 for the hybrid and 2,388 for Ben-Or and Cleve. The ratio of Ben-Or and Cleve to reversible pebbling at least room grows: 2.1, 2.8, 3.8, 5.6.

So the answer, for these trees, is yes. Algebra escapes the pebble law on erasure. With N nodes it needs constant room and about N² operations with no erasures at all, where pennies need room growing with the height or else pay marks. For tree evaluation, then, forgetting can be made free at polynomial cost in time. The toll is the whole cost there.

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

## What this doesn't settle

- For heights two and up it remains open here whether three bits and arbitrary interleaving can beat the whole-call schedule. The Cook–Mertz and hybrid counts are also upper bounds.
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
