# How much can one press forget?

Chapter 21, sections 7–12 and the math specification, theorems 24.10–15,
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
Its polynomial degree and priority questions remain open for review.

See the [definition audit](definition_audit.md) for the path formulation of
92e and the difference between buying a wheel and testing one you own.
The supplemental proofs check [fixed budgets](FixedWheel.lean),
[Kraus trials](KrausDesk.lean), [degree certificates](Degree.lean)
and [integer reserve arithmetic](ReserveGap.lean). The growth classification and the reserve priority comparison remain open.
[The machine proof](ReserveDesk.lean) gives both directions from the actual
button table. [Coq](ReserveButtons.v) checks membership against the
foundation definition. [Try the wiring](growth/reserve.md#try-the-wiring).

## Replay from the repository root

Run the first command with standard Python. It prints reserves, the least
ticket count and paths to a worst pile. The exact rational elimination
in the example calculator is intended for small tables.

```sh
python research/frame/desk_limits.py
python research/frame/check_button_room.py
python research/frame/check_desk_limits.py
python -m research.frame.growth.reserve
python research/frame/growth/check.py .
```

The middle two commands need the repository test dependencies, Coq and
the [pinned Lean environment](../../monograph/checks/lean/README.md).
The new checker recompiles [five discrete bounds](DeskCounts.v), checks the button family against AxThiele, runs
coqchk, rebuilds the Lean results, checks their axiom reports and runs
the ledger and example tests. The last command uses SymPy for independent
finite examples of the growth draft. It cannot certify an asymptotic law.
