# Can another pass save a merge?

Four copies of a two-state machine start together. Give them the same
row of zeros except for two positions where they see 00, 01, 10 and 11.
On any fixed visit schedule, if both positions are always free, the
number on the right stays even. OR needs one or three on the right.
Every position but at most one therefore has to incur a charge.
[TwoSeats.v](TwoSeats.v) proves the lower bound for every such schedule
and attains it on any positive number of full passes.

Three states already behave differently. Try the same three-bit job
in one and two passes. The last argument caps the **product** of pile
sizes. Product 1 means zero bits charged and product 2 means one bit.

```sh
python3 research/frame/scan_budget.py 3 1 3 1
python3 research/frame/scan_budget.py 3 1 3 2
python3 research/frame/scan_budget.py 3 2 3 1
```

The first budget fails. The other two give tables. Read one column per
bit of the input. Choose the first packet for zero or the second for
one, then use the table for the current pass. Its entry at your current
state is the next state. Start at zero. Carry the state across each
pass boundary. A row contains a one exactly when its finish differs
from the all-zero finish.

## Why the calculation works

[The proof](../../monograph/repeated_passes.tex) gives the minimum
product by a finite recurrence. The Python calculator keeps a set of
whole packets. It prunes a branch when a nonzero prefix gives the
all-zero packet, since completing both with zeros would then give the
same finish. It seeks a cheaper answer after each success by reducing
the remaining product limit by one. It is intended for small instances.
The list of columns alone can have $W^{2Wr}$ entries.

[Profile.v](Profile.v) checks the underlying decision recurrence.
`columns_spec` enumerates exactly the legal columns. `one_column`
proves that updating the set preserves precisely the remaining
separation test. `actual_passes` connects packet evaluation to
running one pass after another on the same input. `exact_scan`
checks necessity and sufficiency for every positive width and integer
product limit, including zero. For positive width every legal table
has a nonempty pile. The maximum with one in the code is redundant
on legal tables. No step requires a real logarithm.

[The replay](check_scans.py) also checks the older, simpler upper bound
on input length. Its real-number proofs use the standard library's
classical real numbers, functional extensionality and classical logic.
The finite recurrence, two-state optimum and three-state example use
none of those assumptions. The project keeps the independent comparison
with prior work separate.
