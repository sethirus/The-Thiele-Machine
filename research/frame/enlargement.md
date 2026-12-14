# Where did the old bit go?

Try wiping half a Bell pair. The untouched half still gives heads
half the time. So does the untouched half if I secretly keep the
other bit in a drawer. If I can reach into that drawer tomorrow
and swap the old bit back, I can pass the joint test perfectly.
A genuine wipe followed by local work cannot do that.

This is why matching the two separate readings would prove too
little. We have to match the **joint state** of the safe and every
wire I can still use, and restrict what I may do next.

## The two runs

Start with any joint state of k safe qubits and n working qubits.
Allow a fixed finite schedule of work before the first noise layer
and after each of T layers. Within a stretch of work I may

* apply a channel to the working part that preserves its uniform state,
* receive a fresh zero, for one delivery,
* retire a wire, losing all future access to it.

I can wipe a particular wire by receiving a zero, swapping those
two wires and retiring the old one. This costs one delivery.
[Wipe.replace](Wipe.lean) proves equality with the actual reset
channel used in [91e](refill.md), including its action on correlations
with the safe. A permutation lets me choose which wire goes last.
The schedule may differ from one tick to another. A helper who keeps
measurement results outside the box and chooses future actions
from them would change the model.

Use b deliveries in all. Prepare n+b working wires in the second
run. At each stage divide these wires into m live, q waiting and
r retired positions, where m+q+r = n+b. Label a basis string by
(u,a,z) in that order. Write X for the joint state in the larger
box and x for the smaller, with i and j indexing safe strings.
Keep the following equality for every choice of both indices.

    sum_z X[i,u,a,z ; j,v,c,z] = x[i,u ; j,v] if a=c=00…0
                                  0            otherwise.

[Waiting.ready](Waiting.lean) expresses this sum. The retired bits
can still be entangled with the rest. The sum traces them out. It
does not set them to zero.

1. [Boundary.start](Boundary.lean) appends the b pure zeros. The
   initial joint entropy stays the same by subadditivity and its
   reverse bound with a pure second factor.
2. At a noise tick each differing memory position multiplies the
   corresponding matrix entry by 1−2p. The two retired strings in
   the sum agree. On the surviving entries the two waiting strings
   agree too. Thus exactly the smaller noise factor remains.
3. [Keep.works](Keep.lean) extends a live channel by the identity
   elsewhere. Linearity moves its matrix coefficients outside the
   sum. The extension still preserves the uniform state.
4. [Issue.use](Issue.lean) moves the first waiting digit into the
   live group. Its two indices must both be zero. [Retire.discard](Retire.lean)
   moves the last live digit into the sum instead. Summing first on
   the old retired positions and then on this digit gives the smaller
   partial trace. Both changes are permutations on the enlarged box.
5. [Window.extend](Window.lean) composes these operations and
   [Flow.simulate_prefix](Flow.lean) inducts on the noise layers.
   Every prefix has enough waiting zeros because the remaining
   deliveries were included from the start. Even the initial block
   of work becomes a channel preserving the uniform state. The entropy
   after that block is at least the original entropy.
6. At the end ignore all inaccessible wires and apply the original
   decoder. [Flow.simulate](Flow.lean) gives equality of the two
   decoded joint matrices, for each run and decoder. This suffices
   for every measurement of that output. The statement quantifies
   over runs. It does not assert that a single circuit can implement
   several different schedules selected by an outside observer.

## Matching the printed units and the tests

The memory just before the first noise layer includes any initial
work. The control following the last layer can be the identity.
This puts the before-noise convention in the specification and
the after-noise convention in Lean on the same timeline.

Use ordinary complex density matrices, positive semidefinite and of
trace one. In [Coq](../../monograph/checks/quantum/entropy_from_matrices.v)
label each joint basis vector by the bit on the chosen memory wire.
The diagonal sign matrix U has U² = I. In the entry with row label
i and column label j, conjugation by U contributes the factor
(−1)^(i+j). The half sum of X and UXU keeps exactly the entries
with i=j. The half difference keeps those with i≠j. Adding the
half difference multiplied by s=1−2p to the half sum gives
(1−p)X+pUXU. Coq's coord and [Waiting.cell](Waiting.lean) give
the same entry rule, the latter multiplied across all positions.
The safe is absent from every sign label.

Coq's von_neumann_nats sums −λ ln λ over the spectrum with
multiplicities. Lean's [Site.flip](Site.lean) uses the negative
trace of X log X. Diagonalizing gives the same sum, with the
zero term taken as zero. Division by ln 2 converts both to bits.
The comparison is on paper. The Lean proof uses [Site.all](Site.lean)
directly, so it needs no conversion axiom between proof assistants.

The [matched strings](../../monograph/checks/lean/ThieleBook/SealedMemory.lean)
have amplitude 1/√(2^k). The [YES projector](../../monograph/checks/lean/ThieleBook/MemoryReadings.lean)
therefore gives the printed overlap F, without a further square root.
Write a=(1−2p)², h for binary entropy in bits and S₀ for initial
joint entropy in bits. [Sheets](Sheets.lean) gives

    (1−a)T(kF−h(F)) ≤ a(n+b+k−S₀).

For T>0, one pair and F>1/2 the final wash gives the stronger

    ((1−a)T+a)(1−h(F)) ≤ a(n+b+1−S₀).

At a=0 even one tick excludes that score. For a>0 dropping the
last reserve and rearranging gives the printed supply floor

    b ≥ (1−a)T(1−h(F))/a − (n+1−S₀).

For T=0 the right side is nonpositive by the dimension bound.
At p=0 or p=1 the coefficient of T vanishes. No lifetime ceiling
comes from dividing by that coefficient. The multi-pair proof
handles zero score and nonpositive kF−h(F) separately.

## Replay

From the repository root with the book's Lean environment installed

    (cd monograph/checks/lean && lake build ThieleBook.LastLayer)
    python3 research/frame/check_enlargement.py
    python3 -m pytest -q tests/test_enlargement.py

The [numerical check](../../tests/test_enlargement.py) implements
the two runs separately. It also tries giving the retired bit back.
It cannot replace the induction. These checks concern the storage
and supply claims of 91b. They do not check the remaining clauses
about arbitrary reference dimensions or trace distance in the
specification.
