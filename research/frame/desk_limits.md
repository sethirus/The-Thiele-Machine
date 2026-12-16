# How much can one press forget?

Chapter 21, sections 7–13 and the math specification, theorems 24.10–16,
use [one table of instructions](button_room.md). Each instruction has
fixed wiring. It must give the right inside label after every prefix
through the deadline, from every allowed start. The wheel starts blank.
A ticket allowance of k lets at most k old whole states share one new
whole state on that instruction.

Give the two desks ten presses and 21 settings. On the first desk
every press can be undone if you know the button. On the second
desk even the best wiring has two reachable old whole states that
end together on some button. Pick those two with a fair coin.
Seeing the whole finish still leaves one bit in doubt. Two tickets
per button suffice, so no choice of preparations does worse.

| Ledger | Result and boundary | Lean proof |
| --- | --- | --- |
| 92e | Exact classical labels and a pure blank. Each fixed isometry has a fresh discarded ticket of the specified dimension. The minimum retained dimension is exactly the classical count. With one ticket the move is unitary. | [QuantumDesk.exact](QuantumDesk.lean) |
| 92f | Positive deadline, at least one known button, deterministic wiring. Let K be the least uniform allowance that fits. Worst conditional Shannon loss minimized over faithful wirings is log₂ K bits. | [DeskLoss.minimax](DeskLoss.lean) |
| 92g | A single finite wheel works indefinitely exactly when a nonnegative reserve covers every start and every incoming pile. Real feasibility suffices for an integer reserve. | [DeskForever.real_test](DeskForever.lean) |
| 92h | The long-run rate c in bits per press exists. Multiplying all allowances, even unequal ones, by one positive integer K gives max(0, c − log₂ K). A strict surplus guarantees a finite wheel forever. Equality requires the reserve test. | [DeskRate.scaling](DeskRate.lean) |
| 92i | A fixed wheel passes forever iff it fits through nW−d+1 presses. For m ≥ 2 the two-ticket family has fractional reserves within three and minimum integer width (5·2ᵐ + (−1)ᵐ)/3. | [FixedWheel.test](FixedWheel.lean), [ReserveDesk.gap](ReserveDesk.lean) |
| 92j | With one ticket on every button, a reachable marked cycle forces exponential growth. Otherwise the maximum number of marks on a walk from a start is the exact polynomial degree. | [MarkedWalk.classification](MarkedWalk.lean) |

The quantum proof uses nested spans of the reachable auxiliary vectors.
The [printed proof](../../monograph/quantum_desk.tex) explains why keeping
the ticket histories as orthogonal coordinates gives those spans. Lean
works directly with the invariant subspaces and constructs a matching
isometry on the full space. This concerns exact labels. A general noisy
quantum storage channel has different hypotheses.

In 92f the adversary sees the wiring and may mix reachable ages before
the deadline. The proof describes a distribution by its output weights
and the conditional weights within each reachable pile. A known clock,
a prescribed input source or a physical bath changes the question.
This one-press maximum gives no heat prediction.

For 92g the printed proof eliminates variables. Lean instead approximates
a common multiple of all real weights accurately enough that an integer
violation would have to be smaller than one. For 92h Lean uses natural
logs throughout. Divide both rates by ln 2 to obtain bits. The argument
uses subadditivity and an upper bound on rounded sheets. It does not
depend on the [draft spectral classification](growth/review.tex).
[DeskGrowth](DeskGrowth.lean) now proves both growth bounds in a separate argument.

See the [definition audit](definition_audit.md) for the path formulation of
92e and the difference between buying a wheel and testing one you own.
The supplemental proofs check [fixed budgets](FixedWheel.lean),
[Kraus trials](KrausDesk.lean), [degree certificates](Degree.lean)
and [integer reserve arithmetic](ReserveGap.lean). [DeskPole.rule](DeskPole.lean) relates the degree to the largest pole
order. Both priority comparisons remain under review.
[The machine proof](ReserveDesk.lean) gives both directions from the actual
button table. [Coq](ReserveButtons.v) checks membership against the
foundation definition. [Try the wiring](growth/reserve.md#try-the-wiring).

## Reading the degree directly

In [92j](../../monograph/desk_paths.tex), follow the arrows from permitted
starts. Mark an arrow x → y when the same button sends another place z
to y and y can reach z. Count traversals, allowing a zero-length return.
The [classifier](growth/paths.py) records that second source for each
mark. If no mark lies on a cycle, deleting loops keeps all the marks.
At most n−1 edges therefore suffice to find the maximum. Lean's Earn
counts any subset of the marked traversals, which has the same maximum.
Its score counts unreachable destinations on the original table.
Keeping crossed-out places adds a constant to every live score.

Coq proves the single-lap inequality from the incoming lists. Lean
proves both global bounds directly on the minimum from 92d. The
exponential case gives repeated doubling, without identifying its exact
base. Neither this result nor the example program treats rounding with
more than one ticket. [The general proof](growth/rate.md) handles
arbitrary positive ticket counts. A [small-table calculator](growth/poles.md)
compares an independent calculation with the note's examples.

## Replay from the repository root

Run the first command with standard Python. It prints reserves, the least
ticket count and paths to a worst pile. The exact rational elimination
in the example calculator is intended for small tables.

```sh
python research/frame/desk_limits.py
python research/frame/check_button_room.py
python research/frame/check_desk_limits.py
python -m research.frame.growth.reserve
python -m research.frame.growth.paths
python research/frame/growth/check.py .
```

The middle two commands need the repository test dependencies, Coq and
the [pinned Lean environment](../../monograph/checks/lean/README.md).
The new checker recompiles [six discrete bounds](DeskCounts.v), checks the button family against AxThiele, runs
coqchk, rebuilds the Lean results, checks their axiom reports and runs
the ledger and example tests. The last command uses SymPy for independent
finite examples of the growth draft. It cannot certify an asymptotic law.
