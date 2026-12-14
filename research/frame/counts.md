# What survives a change of question?

Read the [book](../../monograph/monograph.tex) alongside the
[specification](../../monograph/thiele_machine_math_spec.tex).
Run `python3 research/frame/check_counts.py` for the proofs in this group.
The replay builds fresh Coq objects, checks an assumption report for
each named result, checks every module with coqchk and runs the five
chapter examples. The examples catch transcription errors. The proofs
carry the general statements.

| Where to look | Test on the page | What the proof must preserve |
|---|---|---|
| Chapters 8 and 9, row 33 | Write a list, check it, raise the box. Now leave out the check. | [CheckedWrites](CheckedWrites.v) allows any set of lists. At every raise from a clean start it recovers a passing check of that very list, with no intervening write. An always-passing checker can still raise the box on a false claim. A later edit clears the mark and leaves the raised box up. |
| Chapter 10 and the appendix on structure, rows 35 and 36 | Take away the names of the two piles. What must we restore to recover a yes-or-no question? | [CountQuestions](CountQuestions.v) proves that the only choices are the question and its opposite. The two blocks must be nonempty. A separating test needs a name, an actual argument position and two distinct answers. Counting dots and crossings gives a different minimum. Both directions of the partition construction and of the comparison of buckets are checked. |
| The thirty-two digits in the same appendix | Charge for the exceptions as well as the repeating part. | [Descriptions](Descriptions.v) decodes the five flipped positions. It counts all shorter words including the empty word and bounds the number of distinct rows they can name. A decoder may repeat itself. The fraction comparison uses integer cross multiplication. |
| Chapter 11, rows 39 through 41b | Compare the cost of a particular press with the price on its button. | [CountRuns](CountRuns.v) counts every rise even when the next press can lower the reading. A running total stored in the state cannot revisit an earlier state after a paid step. The button that raises the box still has the same price on the next press. The ceiling on a capable button differs from a ceiling on an actual raise. |
| Chapter 12, rows 43 and 44 | Separate two items that a coarser grouping joins. Then count the candidates at the leaves of the test. | A single Boolean question witnesses a failed refinement. The recursive leaf counts add the sizes of the disjoint groups routed left and right. The price bound needs at least as many paid steps as the depth, or the separate share condition on **each** test. An average over the full run cannot replace that condition. |
| Chapter 13, rows 46 and 47 | Try the stamp first. Then try CHECK followed by the stamp. | The board calculation allows any natural price for CHECK. Both trials reach yes. The second costs the first plus the check price. The guarded variant requires a previous check. |

For an arbitrary set the Boolean membership test used to name a block
is a classical choice. The Coq statements take the decision as an
explicit input. Likewise the two-valued witness to a failed refinement
uses a pair of items and compares their old labels. On a finite set one
can give each old group a distinct number. The [finite proof](../../minimal/Grouping.v)
takes the old group number itself as a question when refinement fails.

The count for three ballots covers the stated vote. The general
impossibility credited to List and Pettit is outside that calculation.
The receipt records a successful check under the stated rules. It
certifies neither a checker's honesty nor unobserved edits.
