# Which comparisons survive rounding in the heat table?

[Precision.lean](Precision.lean) checks the numbers in the chapter 20
table against the real logarithm. We use units of room-temperature kT.
An error here means the quoted amount after the ± sign. These calculations
assign no sampling distribution or confidence level to it.

| Comparison | At the printed values | Allow half a unit in each last printed digit |
|---|---|---|
| Jun, Gavrilov and Bechhoefer, tilted trap | The work estimate 0.71 lies less than 0.03 above ln 2. | The offset still lies strictly between zero and one quoted error. |
| Same trap without tilt | 0.05 lies within twice 0.03 of zero. | The conclusion can change. For instance 0.054 exceeds twice 0.026. Both round to the printed values. |
| Hong and colleagues, magnetic bits | (1.45 − ln 2)/0.35 is about 2.16. | For any estimate in [1.445, 1.455] and error in [0.345, 0.355], the ratio is strictly between 2.11 and 2.21. |
| Dago and Bellon, feedback | 0.78 ln 2 exceeds the reported work 0.53 by between 2 and 2.2 times 0.005. | If 0.78 is rounded to a hundredth, the effective-temperature benchmark exceeds the work by less than 0.020. Even work plus one quoted error stays below the room-temperature benchmark. |

The magnetic discrepancy cannot come solely from rounding these two
quantities to the nearest hundredth. A different normalization or a
different error estimate would require another calculation. For the
feedback experiment, the book calls 0.78 approximate. The half-digit
range is a sensitivity test, with no claim that it is a measured error
bar. The nominal comparison omits uncertainty in the temperature ratio.
It cannot decide statistical compatibility. Neither work comparison
determines heat without an energy balance.

Run `python research/frame/check_completion_pass.py` from the repository
root. It checks the input rows in the manuscript, runs Lean and inspects
the axioms of all five results. The two experimental reviews HEAT and
L-73g stay open. To reconcile the magnetic statement, obtain the original
five-trial estimate, its error definition and the reference used in the
comparison. For the feedback statement check the exact preprint cited,
the effective bath calibration and which measurements the loop used.
Verify the other materials and the unequal-well protocol at source as well.

The December 16 source check returned HTTP 403 on all nine public
requests, including a retry with expanded network permissions.
The requests covered the [Science Advances paper](https://www.science.org/doi/pdf/10.1126/sciadv.1501492),
the European and US PubMed Central DOI lookup services and a candidate
Europe PMC article page, the [tilt](https://arxiv.org/pdf/1408.5089)
and [feedback](https://arxiv.org/pdf/2602.06560) preprints, the
[APS tilt paper](https://harvest.aps.org/v2/journals/articles/10.1103/PhysRevLett.113.190601/fulltext),
the [unequal wells paper](https://journals.aps.org/prl/pdf/10.1103/PhysRevLett.117.200601)
and the [glass bead paper](https://www.nature.com/articles/nature10872.pdf).
A failed request supplies no evidence about a paper's contents.
