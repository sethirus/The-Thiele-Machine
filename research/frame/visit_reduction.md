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
to S−1. It proves no hardness statement for a two-input visiting target.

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
statement in spec:hard. The reversible transfer to T24 still needs the
new sink and the projection argument above. The citation of the
1980 result in the introduction is secondary evidence. Checking the
original reduction and the omitted details of the extended abstract
remains open.
