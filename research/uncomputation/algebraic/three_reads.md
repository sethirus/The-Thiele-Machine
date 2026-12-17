# How often must three borrowed bits read the tree?

Take the binary register program in [the comparison](README.md). Each
read adds one Boolean function to one bit, possibly using the other bits
and at most one input (one leaf or one entire table). The position and
target of each read are fixed. All eight starting register contents must
be restored except for adding the answer to one designated bit.

**Counting bound.** With n ≥ 2 vertices, the program takes at least
4n − 4 operations, even if it can interleave work on different children.
The lower bound uses a finite permutation enumeration. It applies to
these bit updates. The broader model allowing an arbitrary permutation
at each read still has the separate [Lean bound](Calls.lean).

| Height | Earlier lower bound | Three-bit lower bound | Whole-call construction | [Partial child calls](README.md#what-if-a-child-leaves-work-behind) |
|---:|---:|---:|---:|---:|
| 1 | 8 | 8 | 8 | 8 |
| 2 | 21 | 24 | 36 | 32 |
| 3 | 45 | 56 | 148 | 108 |
| 4 | 93 | 120 | 596 | 356 |
| 5 | 189 | 248 | 2,388 | 1,156 |

## Reduction

Restrict each table to the product of its two arguments and a private
input bit. The answer is now the conjunction of n independent bits.
The program gives the identity unless all are one. On that last
assignment it flips the output. A wipe would identify two starts on
the first use and make restoration impossible.

[The circle proof](../../../monograph/tree_calls.tex) shows that every
bit occurs at least twice. If one occurs twice, each intervening arc
has length at least 2(n−1)−1, which gives the desired bound. Otherwise
all bits occur at least three times. It suffices to rule out five bits
occurring exactly three times, since then the total is at least
3·4 + 4(n−4).

To keep just a subset of variables, fix all others to one. Push constant
permutations to the end. In detail, write each gate as a variable part
times its value at zero. The variable part at one is an involution
(possibly trivial), since the two alternative updates toggle the same
target under control of the other bits. Moving a constant past such
a part conjugates it, preserving that property. The final constant
is the identity by setting all retained bits to zero. Thus we obtain a
circular order of reads, with each gate either off or a fixed involution.
Rotating the order conjugates the product on each assignment. Reversal
inverts it. Both preserve the identity test.

## Which circular orders need checking?

Pick a variable x with three occurrences. Write the product on x = 1 as

    X₁ U X₂ A X₃ B.

On x = 0 we have U A B = 1. Suppose U misses y. Comparing y = 0
and y = 1, the value of A X₃ A⁻¹ must change exactly when every
remaining bit is one. Indeed B = A⁻¹ U⁻¹, and all outside factors
are fixed as y varies. Thus A contains every variable other than x.
If y occurs just once in A, write A = P Y Q. The comparison cancels
P, so Q must contain every variable other than x and y. Reversing the
circle gives the same test for B with the prefix in place of Q.

Insert the three copies of each new letter in every multiset of three
gaps around the previous circle. Deleting that letter is valid by the
restriction above. Keep orders passing the arc test, identifying
renamings, rotations and reversals. There are 2, 4, 8 and 12 orders
at two, three, four and five letters. Each surviving five-letter
order contains at least one of the three four-letter rows below,
up to these symmetries. [three_reads.py](three_reads.py) checks this
cover before running the permutation search.

## The remaining four-letter check

After reduction to four variables there are twelve positions. A trivial
gate could be deleted, leaving one variable with at most two reads in
at most eleven positions. The circle proof requires twelve. Thus all
gates are nontrivial. Setting just one variable to one shows that its
three gates multiply to the identity. Two involutions p and q determine
the third, which must equal pq since pq itself must be an involution.

[ThreeReads.cpp](ThreeReads.cpp) lists the 763 nonidentity involutions
of eight states and all 40,110 such ordered triples. Conjugating all
gates at once preserves identity. For letter 0 it suffices to use 33
representatives. The program checks orbit coverage by equality of sets.
It tries all choices for letters 3, 1 and 2, pruning only when a proper
subset already fails the identity test. The masks use bit i for letter
i. Masks 9, 3, 5, 12, 13, 10, 11, 6, 7 and 14 cover all pairs and triples.
The last check asks whether mask 15 ever gives a nonidentity.

| Order | Assignments passing on letters 0,3,1 | Passing all proper subsets | Nonidentity on all four |
|---|---:|---:|---:|
| 012031203123 | 21,202,380 | 2,901,164,536 | 0 |
| 012031203213 | 21,202,380 | 3,768,796,296 | 0 |
| 012301230123 | 12,588,108 | 2,353,273,512 | 0 |

Run `python3 research/uncomputation/algebraic/three_reads.py` at the
repository root. The scalar composition code also works on CPUs without
the byte shuffle instruction. This proof leaves a gap of twelve reads
at height two. It gives no optimality result for arbitrary interleaving
there, or for the larger fields or hybrid programs.
