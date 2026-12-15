# An occupied wire in a tree calculation

## When a wire can give permission

In the formal label game, write a fresh symbol C on a borrowed register. A legal toggle XORs a tree label into a destination if each parent is present alone in another register. With no wire-to-wire operation, no move can toggle C. The borrowed register always contains C, so it supplies no parent. Removing every move targeting it leaves a legal play on the other registers with exactly their original trajectories. Conversely, every play on the original registers extends by leaving the borrowed one alone. This preserves reachability and minimum time for goals on the ordinary registers with exact return. It applies independently to any number of distinct borrowed labels. Even if wipes are allowed, wiping C would destroy its sole occurrence and make exact return impossible. This proof depends on the formal instruction set.

## When a wire can control a Toffoli

Use read-only input bits and a controlled-controlled-NOT (CCX, or Toffoli) gate. Each gate XORs the product of two distinct wires into a third distinct wire. Write O for the output, C for the arbitrary borrowed bit, and a,b,c,d for the four inputs. The following four gates form an operation U:

    O ^= a*b
    C ^= O*c
    O ^= a*b
    C ^= O*c

The two uses of the incoming O cancel. U toggles C by abc and restores O for either initial value. Now run U, toggle O by C*d, run U again, and toggle O by C*d again. The borrowed C returns intact. The two output toggles differ by abcd. These ten ordinary Toffolis implement the four-input AND oracle. With O as the only writable wire, every allowed gate touching O XORs a polynomial of degree at most two in the read-only inputs into O. The sum of those polynomials still has degree at most two, whereas abcd has degree four. This proves a strict feasibility separation under the same gates, with an arbitrary initial output, even if NOT and single-control NOT are allowed. The ten-gate construction uses reassociation and can temporarily borrow O. It is an upper bound on gate count.

## Fifteen AND nodes, sixteen independent inputs

One of the stated blank wires is the output. The circuits also work if the output starts with either value: they XOR the AND of all sixteen inputs into it. The other blank wires return to zero and the loan returns bit for bit. The two columns show ordinary Toffolis plus explicitly counted resets. Resets have classical basis-state semantics.

The following counts are for the initial recursive schedule family. The five-wire zero-reset benchmark is improved below.

| Root-inclusive blank wires | Borrowed wires | Zero resets | One reset available |
|---:|---:|---:|---:|
| 5 | 0 | 61 CCX | 43 CCX + 1 reset |
| 5 | 1 | 56 CCX | 42 CCX + 1 reset |
| 6 | 0 | 49 CCX | 37 CCX + 1 reset |

**Construction.** Start with the balanced AND tree. Split out a proper internal subtree A and replace it by one wire in the remaining tree B. With a blank temporary, compute A into it, apply B to the output, and compute A into the temporary again to clear it. With classical inputs the last step may instead reset the temporary for one mark. With a dirty temporary use A, B, A, B. The two applications of B cancel the term from the original dirty value because the remaining function is the product of that temporary and the other controls. During A the eventual output can serve as dirty scratch and must come back intact. During B the temporary serves as a control. The algorithm chooses the least instruction count among these recursive splits and allocations of at most one reset. The table compares constructions in this family. The minimum among all legal circuits is unknown here.

**Replay.** Run `python research/borrowed_room/and_tree.py`. It simulates every emitted elementary gate on the full truth table. The four-input check covers all 64 input, output and catalyst assignments. Each sixteen-input borrowed-wire check covers 262,144 assignments. The verifier compares every final wire with its specification. Zero-reset circuits consist only of exact Toffoli permutations and therefore also implement the coherent oracle on superpositions. The one-reset truth tables establish the classical contract only.

## Can five writable wires meet the 56-gate benchmark without a loan?

Yes. The [balanced schedule](and16-balanced.ccx) uses 56 ordinary Toffolis. Permitting reassociation of AND gives a [54-gate schedule](and16-regrouped.ccx). Each file is a complete straight-line circuit, with one triple of wire numbers per gate. The last number is the target. Wires 0 through 15 are read-only inputs, wire 16 is the output with arbitrary initial value, and wires 17 through 20 start and finish at zero. There are no resets. The replay command above checks both circuits on all 131,072 assignments.

The search allowed an intermediate that still had a job later to serve as dirty scratch during another subcalculation, provided it was restored before its next use. In the balanced construction five gates form the product of the first four inputs, 46 use that product, and five undo the preparation. In the regrouped construction those counts are 7, 40 and 7, with the first five inputs grouped together.

For a hand check of the 54-gate circuit, write Pj for the product of inputs 0 through j, inclusive. Gates 1–15 leave P4, P7 and P9 on wires 20, 19 and 18, respectively, with wire 17 blank. Gates 16–19 put P11 on wire 17 and restore the output. Gates 20–23 toggle **the already occupied wire 18** by P13 and restore the output again. The next four gates toggle the output by the current wire 18 times inputs 14 and 15, while restoring wire 17. Gates 28–31 undo the change to wire 18. Gates 32–35 toggle the output by its restored value times inputs 14 and 15. The two contributions involving P9 cancel, leaving exactly P15 added to the output. Gates 36–54 undo the remaining preparation. These cancellations work for either initial output value.

These witnesses dispose of a proposed lower bound above 56 for five wires. They determine neither the unrestricted minimum nor how fast a better borrowed-wire circuit could be.

## Replay the proof

Run `python research/borrowed_room/check_wires.py` with Coq 8.18.
[The argument in both editions](../../monograph/occupied_wire.tex)
specifies the two straight-line circuits by groups of gates. The replay
expands those instructions and compares every triple with the files.
The two controls can exchange places. The target cannot. Reading the
second A backwards and, in the shorter circuit, the second B backwards
matters for reproducing the exact sequences.

[Wires.v](Wires.v) treats ordinary and borrowed slots as separate arbitrary
index sets. Each borrowed slot has a Boolean recording presence of its
private name. A toggle changes only the ordinary payload. Projecting a play
that returns every name deletes all moves on loans. Extending the shortened
play does nothing at all to the loans, including their payloads. The proof
counts ticks and wipes in both directions. The parity proof even allows a
control to occur twice, which includes every legal smaller gate.

For the two files and the original 56-gate construction with the extra loan,
the checker proposes a Boolean expression for every intermediate wire.
Coq verifies each proposed state against one actual gate, then checks the
whole output vector against the product of the sixteen original inputs.
It also checks the wire indices, read-only inputs, distinct controls and
target, and total length. The replay rejects new assumptions and calls
`coqchk`. The six recursive benchmarks are also replayed by the truth table
checker. The reset cases concern ordinary classical inputs.
