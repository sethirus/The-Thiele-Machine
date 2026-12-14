# What one machine lets the next one do

The [manuscript](../../monograph/monograph.tex) and
[specification](../../monograph/thiele_machine_math_spec.tex) use the
same four tests. The [replay](check_gates.py) associates each printed
statement and ledger row with the exact Coq results it uses. Run
`python3 research/frame/check_gates.py` from the checkout. It builds
the sources in an empty directory, checks the assumptions for every
named result, then submits all seven modules to coqchk.

| Book and ledger | Specification | What to check |
|---|---|---|
| Chapter 11, 42b | Drawing the return arrows | The return arrow is a test on a free step. It need never be executable. Use the reverse comparison, since the reading need only be preordered. |
| Chapter 14, 48b | Cutting the reset wire | SET and RESET together force both comparisons. Removing RESET permits a rise and leaves both starts at up. |
| Chapter 14, 50a and 50b | One change from no to yes and its remark | The listing may have blank slots forever. A guess reads a bounded prefix. Each slot of the reverse construction needs two consecutive guesses for one number. The cup tells whether the event has happened so far. |
| Chapter 16, 58a to 58d | Standing on the box | Check both the upward condition chosen in 58b and its preservation. The lower run witnesses a distinction even if permission never comes. A blocked upper press retains its price. |
| Chapter 16, 58e to 58g | Standing on the box | Project to the lower word and count upper charges separately. The tower numbers its bottom zero in Coq. Gate k in the program is gate k+1 on the page. |
| Chapter 16, 58h | Reading more than the yes | An open gate alone permits the lower record to keep climbing. A read sees the final value if each actual lower step from an open state fixes that value. |
| Chapter 17, 62 | An established box does not rest on itself | Check both ends of the earlier passing check. Inferring truth from the pass additionally requires soundness. |
| Chapter 17, 63a | What a scrap of history can certify | The test sees only the prefix. Waiting must be legal. No conclusion is drawn at a terminal record. |

## Matching the proofs

[The new proofs](Gates.v) address differences that matter when using the
older checks.

* **strict_bill** takes an arbitrary strict upper rise and a lower bound
  c on earning permission at this start. The upstairs result need not
  already be described by a yes-or-no question. **tight** supplies the
  one-mark cup construction for every positive stack size.
* **final_read** assumes only that a permitted lower step leaves that
  record fixed. Requiring every higher abstract record to be identical
  would rule out unused records as well.
* **both_ends** uses a strictly earlier check. The older result admitting
  a simultaneous check proves that it began down. It would be wrong to
  infer that a simultaneous check also ended down.
* **scrap** needs an allowed different successor, which a strict rise
  supplies. No rank function or finite bound on the remaining climb is
  required. The two extensions share every observed tick.

The listing argument gives explicit transformations of total stage
procedures. It does not decide whether an arbitrary program is total.
The replay checks the mathematics. Bibliographical priority and the
wider claim about physical systems require their own evidence.
