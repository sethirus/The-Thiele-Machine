# Two different sink questions

T24 asks for a visit on arbitrary dependency graphs. The mathematical
edition's `spec:hard` asks for the sink alone in the reversible game on
graphs with at most two inputs per vertex. The three-vertex path has a
two-pebble visit and no two-pebble persistent finish. Simply substituting
one goal for the other would change the decision problem.

[The shared passage](../../monograph/visit_decision.tex) gives polynomial
space membership by halving the trip. It gives a polynomial reduction
between the two reversible problems. [VisitReduction.reduction](VisitReduction.lean)
proves the equivalence at stock |B|+2 for any finite set B of padding
sources. Its only special output is a new sink requiring all padding
sources and the old answer simultaneously. The theorem includes B empty.
The simple stock-zero and stock-one cases in the text can be mapped to
fixed no and yes instances. In the ordinary game a visit suffices because
unconditional lifts can clear every other node.

Run `python -m research.frame.check_visit_reduction`. It checks the Lean
dependencies and compares both questions on all 4,306 ordered DAG and
stock pairs of size at most five with stock between two and the graph
size. The target is the last vertex. The reduction preserves acyclicity
and the single sink of a single-sink input. It can increase the fan-in
to S−1. The padding argument alone leaves the two-input question undecided.

## A reduction that keeps the two-input limit

Let V be the smallest visiting stock and P the smallest stock leaving
the target alone. Then V ≤ P ≤ V+1. To see the upper bound, stop
at the first visit. Keep the target and reverse everything before
placing it. All the old inputs are still available in reverse order.
[VisitReduction.undo and extra](VisitReduction.lean) also handle a
prefix that touched the target earlier. Skip any toggle on that
target and keep it present on both sides of the step.

On page 12 of the [author copy](tree_stocks.md), Theorem 5 gives
hardness of distinguishing P ≤ S from P ≥ S+K for every fixed
positive K. Put K=2. In the first case V ≤ S. In the second V ≥ S+1.
The same graph and stock therefore work for a visit. A one-unit gap
would fail on the three-vertex example above.

There is also a direct transfer from any persistent decision on a
two-input graph with one sink. Theorem 6 on the same page gives a
polynomial construction R(G,G) with the same restrictions and
persistent price 2P+1. Its visiting price lies in [2P, 2P+1].
It can be visited with 2S+1 precisely when P ≤ S. The plus one
in this argument belongs to the reversible product. The standard
product has a minus one.

The Lean theorems `gap` and `productPrice` take the price promises as
explicit hypotheses. The replay also tests the one-spare inequality
on all 5,405 pairs of an ordered DAG of size one through five and a
target vertex, including sources. Supply `--pdf PATH` to the replay
to check the author PDF digest and the exact statements of both
external premises. The conference paper refers readers to the full
version for missing proof details on page 7.

## Source review

On the review following d86b7b3, [Lauria's solver documentation](https://github.com/MassimoLauria/pebble/blob/f6429bdb86fa0fcfea0780734e24579ed9d54bcf/README.org)
distinguished the two games and the separate persistent option in
“Black pebbling”, “Reversible pebbling” and “Persistent pebbling”.
The README at that revision has SHA-256
`2d1a05c9f285b13c337d0f1878ba3f09a8a318578d4ded24bf4e65bf39355540`.
It supports the move conventions only. The [Chan et al. text](https://arxiv.org/pdf/2305.19104)
returned HTTP 403 on the normal and escalated downloads. The source
audit remains open. Compare the sink count, fan-in, endpoint, and
budget transformation in Theorem 3.2 and its proof, then check the
ordinary-game statement against the Gilbert–Lengauer–Tarjan reduction.
Neither the finite tests nor the endpoint reduction proves those starting
hardness results.

The alternate searches after d86b7b3 also returned HTTP 403 at the
connection stage, both with and without escalation. These included
the arXiv HTML and export PDF for 2305.19104, ECCC's 2015 archive,
the KTH, Lauria, UCSB and Princeton publication pages, OpenAlex and
SIAM. No bibliographic details or theorem statements were inferred
from those failed requests.

The [conference paper](tree_stocks.md) recovered after 70b5c73 gives
a direct check of both decision statements. In the author copy, §II.C
on PDF page 5 fixes the empty start and singleton goal. Theorem 3 on
page 8 gives a polynomial construction with one sink and at most two
parents per vertex. Its reversible cost is the threshold for a true
formula and one more for a false formula. On page 12 Theorem 5 covers
both games with any fixed positive additive gap. Set the gap to one.
Every integral price is then on one of the two sides of the promise.
In the standard game a visit can be cleaned by unrestricted removals
at the same stock. Thus this theorem also supports the ordinary-game
statement in spec:hard. The two-unit gap gives the reversible transfer directly. The citation of the
1980 result in the introduction is secondary evidence. Checking the
original reduction and the omitted details of the extended abstract
remains open.

On December 17, 2026 the arXiv full version (2305.19104, version 1) and
the conference author copy were both read, and
[the statements were matched clause by clause](../papers/reviews/pebbling_hardness/README.md)
against ledger row T24 and Proposition spec:hard. That record supersedes
the failed requests above. Theorem 3.2 of the arXiv text is Theorem 3 of
the conference paper, and Theorem 3.4 is Theorem 5. The gadget lemmas and
product proofs of the full version were not checked line by line. The
Gilbert–Lengauer–Tarjan paper returned HTTP 403 at SIAM, ACM and
Princeton and is known here through Chan and his coauthors; its own move
rules and fan-in bound were not checked. The ordinary-game statement for
one sink and fan-in two is Theorem 3.4 of the arXiv text with gap one,
in the game without sliding.
