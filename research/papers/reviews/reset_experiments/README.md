# Row 73g against the laboratory reports

Ledger row 73g summarises what Chapter 20 says about experiments that
reset one bit. This review read each report on December 17, 2026 and
matched every sentence of the row and every figure the chapter prints.
[The passage record](passages.json) holds each location with a short
identifying fragment and the SHA-256 of each file.

**Status on December 20, 2026.** The replacements P5, P10, P15, P18 and P19 and the addition P22 are now in the book and the ledger, and the row's second sentence was narrowed to the figures that carry an error; the additions P8 and P9 were not made. `verify.py` exits with status 0 on the current text. The verdicts and the quoted "now" text record the book as read at the review's base commit.

The result in one paragraph. Every figure the chapter prints is in its
source with the same value, error, unit and quantity. Two sentences of
the row say more than the sources carry. "With the reported errors" does
not hold for the molecular spins or for the unequal wells, because the
chapter prints no figure for either. "Unequal wells gave a smaller work
figure" is half of the result: a reset to the larger well took less work
than ln 2 and a reset to the smaller well took more. Five sentences in
the chapter and its Sources need the same two corrections or a statement
of which average was fitted.

## What was read

| Report | Version read | Extent |
|---|---|---|
| Jun, Gavrilov and Bechhoefer, High-precision test of Landauer's principle in a feedback trap | [arXiv 1408.5089v1](https://arxiv.org/pdf/1408.5089v1), August 16, 2014, 7 pages | in full, with the supplement |
| Gavrilov and Bechhoefer, Erasure without work in an asymmetric, double-well potential | [arXiv 1607.02458v2](https://arxiv.org/pdf/1607.02458v2), October 17, 2016, 16 pages | main text, pp. 1–4; the supplement was not read |
| Dago and Bellon, Fooling the Landauer bound with a demon biased thermal bath | [arXiv 2602.06560v2](https://arxiv.org/pdf/2602.06560v2), February 23, 2026, 7 pages; version 1 compared | in full |
| Bérut, Petrosyan and Ciliberto, Information and thermodynamics: experimental verification of Landauer's erasure principle | [arXiv 1503.06537v1](https://arxiv.org/pdf/1503.06537v1), March 23, 2015, 26 pages | pp. 1–7, 9–17 and the reference list on p. 25 |
| Bérut, Petrosyan and Ciliberto, Detailed Jarzynski equality applied to a logically irreversible procedure | [arXiv 1302.4417v3](https://arxiv.org/pdf/1302.4417v3), June 1, 2014, 6 pages | pp. 1, 3–4 |
| Hong, Lambson, Dhuey and Bokor, Experimental test of Landauer's principle in single-bit operations on nanomagnetic memory bits, Science Advances 2(3), e1501492 | published article, [full-text XML from PubMed Central](https://eutils.ncbi.nlm.nih.gov/entrez/eutils/efetch.fcgi?db=pmc&id=4795654&rettype=xml), PMC4795654 | abstract, Results and Discussion; the supplement was not read |
| Gaudenzi, Burzurí, Maegawa, van der Zant and Luis, Quantum-enhanced Landauer erasure and storage | [arXiv 1703.04607v2](https://arxiv.org/pdf/1703.04607v2), April 21, 2017, 9 pages | main text, pp. 1–4, Appendices C and D |

Published versions that were **not read**: Physical Review Letters 113,
190601 (Jun); Physical Review Letters 117, 200601 (Gavrilov and
Bechhoefer); Physical Review Letters 137, 147101 (Dago and Bellon, whose
published title, "Shifting erasure cost below the Landauer bound with a
demon-biased thermal bath", volume and article number were confirmed in
the Crossref record only); Nature Physics 14, 565–568 (Gaudenzi; the
Delft repository file holds only the author correction, and the Zaragoza
repository returned HTTP 403); Nature 483, 187–189 (Bérut and colleagues
2012, which the book says it cites through the 2015 paper). Only the Hong
paper was read as published. A figure may differ between a preprint and
its published version; none was compared.

## The row, sentence by sentence

| | Sentence | Verdict | Where |
|---|---|---|---|
| s1 | Jun, Gavrilov and Bechhoefer's slow bead reset gave a slow-limit average work estimate of (0.71±0.03)kT, near kT ln 2. | supported with qualification | Table I, p. 4: asymptotic work, stated error ±0.03, full erasure 0.71, in units of kT; the caption calls it compatible with ln 2 ≈ 0.693. It is the intercept of a fit against inverse cycle time (before equation 3). Work from Sekimoto's formula (p. 3). Qualifications: preprint read; the paper says particle (200 nm, fluorescent, p. 2), never bead. |
| s2 | The chapter compares glass beads, magnetic bits and molecular spins, with the reported errors. | **not supported as written** | Errors are printed for Jun (0.03 twice), Hong (0.35) and Dago and Bellon (0.005). No figure is printed for molecular spins or for the unequal wells. The glass-bead constant 0.72 has no error in its source. |
| s3 | Unequal wells gave a smaller work figure. | supported with qualification | Gavrilov and Bechhoefer, p. 2: larger well 0.25 ± 0.07 at size ratio two, symmetric trap 0.72 ± 0.08; "above the limit when erasing to the smaller well". |
| s4 | Dago and Bellon's feedback loop used information about the memory. | supported | p. 2: the potential centre switches each time the cantilever crosses the midpoint, through a comparator with hysteresis. p. 5: the loop "remembers" which well was occupied. |
| s5 | Their reported work lay below the room-temperature benchmark and near the floor at the loop's effective temperature. | supported with qualification | Figure 2 caption, p. 3: work 0.53 ± 0.005, heat 0.54 ± 0.02, in units of kT at room temperature (p. 2). Equation 7, p. 4: floor 0.54 = 0.78 of the room-temperature value. The work is 2.1 of its quoted errors below 0.78 ln 2 = 0.5407. The 0.78 is a computed weighted average (p. 4) with no stated uncertainty. |
| s6 | In the laboratory reports I found, the payment measured was heat or work | supported with qualification | A statement about the author's search. It agrees with the six reports read; see the table below. |
| k1 | cited (the experiments named in the chapter); | supported with qualification | Each has a Sources entry. Four were read in preprint. |
| k2 | the reading of the loop through the third condition is mine | supported | Marked as the author's reading. The paper's own account is a demon in the feedback loop (p. 5). |

## The chapter's figures, one by one

| Figure in the chapter | Source | Location | Match |
|---|---|---|---|
| (0.71 ± 0.03) kT, slow-limit work with tilt | Jun | Table I, p. 4 | yes; 0.017 from ln 2 |
| (0.05 ± 0.03) kT without tilt, within two quoted errors of zero | Jun | Table I, p. 4; p. 3 for the protocol | yes; 1.67 errors from zero |
| 0.693 kT | Jun | Table I caption | yes |
| (1.45 ± 0.35) kT, five trials | Hong | Results, paragraph before Figure 4 | yes; printed with (6.09 ± 1.43) zJ |
| within two standard deviations | Hong | abstract; Discussion, first paragraph | yes, as a quotation; see the notes |
| (1.45 − ln 2)/0.35 ≃ 2.16 | arithmetic | | yes: 2.162 |
| molecular spins at one kelvin | Gaudenzi | p. 2 | yes; no figure printed in the chapter |
| unequal wells, work below kT ln 2 | Gavrilov and Bechhoefer | p. 2 | only for the larger well |
| (0.53 ± 0.005) kT, room temperature for T | Dago and Bellon | Figure 2 caption, p. 3; p. 2 for units | yes |
| "the apparent violation ... feedback loop." | Dago and Bellon | Conclusion, p. 5 | yes; the source sentence continues after a comma |
| effective temperature about 0.78 of room temperature | Dago and Bellon | p. 5; equation 7, p. 4 | yes |
| 0.78 × 0.693 = 0.54 | arithmetic and equation 7 | p. 4 | yes: 0.5405 |
| B = 8.15 kT·s | Bérut 2015 | p. 13 | yes; the fitted mean is over successful trials |
| fitted constant 0.72 kT | Bérut 2015 | p. 14 | yes; no error given |
| about 3,000 s above 8 kT; about ten seconds at 2.2 kT | Bérut 2015 | p. 7 | yes |
| a bead about two millionths of a metre across | Bérut 2015 | p. 4: radius 1.00 ± 0.05 µm | yes |
| bound ln 2 + p ln p + (1 − p) ln(1 − p); zero at one half; 0.368 at 0.9 | Bérut 2015 | equation 27, p. 17 | yes: 0.3681 |
| ln(2p) on successful paths; 0.588 at 0.9 | Bérut 2013, Bérut 2015 | equation 9, p. 4; equation 25, p. 17 | yes: 0.5878 |

Figures in the sources that the chapter does not print, used in the
proposed text: Gavrilov and Bechhoefer 0.25 ± 0.07 and 0.72 ± 0.08
(p. 2); Hong (4.2 ± 0.9) zJ, which the paper gives as (1.0 ± 0.22) kT at
300 K; Gaudenzi (1.1828 ± 0.3322)·10⁻¹⁶ erg per molecule against
kT ln 2 = 0.9570·10⁻¹⁶ erg per bit at 1 K (p. 3), which is
(0.86 ± 0.24) kT and 0.68 of its error above the floor; Dago and Bellon
heat 0.54 ± 0.02.

## What each experiment measured

| Experiment | Quantity | Where |
|---|---|---|
| Bérut and colleagues | heat, as the heat dissipated by the tilting drag force; the heat of the barrier stages was not measured | 2015 paper, p. 10 |
| Jun, Gavrilov and Bechhoefer | work, from Sekimoto's formula on the imposed potential | p. 3 |
| Gavrilov and Bechhoefer | work | abstract, p. 2 |
| Hong and colleagues | energy transferred by the applied field, from the area of hysteresis loops, reported as dissipation | Results |
| Gaudenzi and colleagues | work from magnetization against field, which they say quantifies the heat dissipated | pp. 1–2 |
| Dago and Bellon | work and heat, measured separately | p. 3 |

So "heat or work" holds for all six. None reports a payment in another
quantity.

## Mismatches

1. **Row, s2.** The chapter does not give the reported error for every
   material it names. For molecular spins it gives no figure at all.
2. **Row, s3, and three sentences of the book.** Chapter 20 says the
   2016 measurement "found values below kT ln 2" and that the "average
   erasure work fell below kT ln 2"; the Sources entry says "below
   kT ln 2 when the two wells are not alike". The paper reports work
   below ln 2 only for a reset to the larger well and above it for a
   reset to the smaller (p. 2).
3. **The fit to the 2012 data.** The chapter says "They fitted the mean
   heat to kT ln 2 + B/τ, where τ is the allowed time". The fitted
   quantity is the mean heat over the trials that ended in the chosen
   well (p. 12), and τ is the time of the tilting stage. The whole
   procedure lasts τ plus two seconds (p. 7). The Sources entry writes
   the fit with the unconditional mean.

Notes that are not mismatches:

* Hong's five-trial figure in zeptojoules, divided by kT at 300 K, is
  1.47; the paper prints 1.45. The error converts to 0.35 as printed.
  Either way the figure is more than two of its errors above ln 2 (2.16
  or 2.25), as the chapter observes. The other figure in the same
  paragraph, (1.0 ± 0.22) kT, is within two (1.39). The paper does not
  say which figure its two-deviation sentence refers to. Its error is a
  combination in quadrature of the uncertainties in the measured
  variables, of which the variation among the five trials is one.
* In the Dago and Bellon preprint the case with negative hysteresis is
  described as 30% above the bound in the text of p. 3 and as 120% of
  the bound in the Figure 2 caption and equation 8. The book does not
  use that case.
* "In Sergio Ciliberto's laboratory" is the book's phrase. The pages
  read give the Lyon address and list Ciliberto and Lutz as authors of
  the 2012 report.
* "Two teams derived that grouped relation independently" was the
  book's sentence until December 21, 2026. The 2013 paper credits
  Vaikuntanathan and Jarzynski, and Kawai and coworkers. The word
  independently is not in the pages read. The book now names Kawai,
  Parrondo and Van den Broeck with the year 2007, and says the 2013
  paper also cites Vaikuntanathan and Jarzynski's 2009 paper.
* For the unequal wells the measured 0.25 ± 0.07 lies 1.4 errors below
  the paper's own equation 1 at size ratio two, which gives 0.347. The
  paper says its virtual potential adds corrections described in the
  supplement, which was not read.
* `monograph/checks/ch20_heat.py` checks the Jun and Hong arithmetic
  and the two bounds at nine in ten. It holds no check for the product
  0.78 × 0.693 or for the unequal wells. `verify.py` here checks both.

## Proposed text

Row 73g, second and third sentences (the rest of the row unchanged):

> The chapter compares glass beads, magnetic bits and molecular spins,
> with the reported error for each figure that has one. With unequal
> wells a reset to the larger well gave a smaller work figure and a
> reset to the smaller well a larger one.

`passages.json` holds the full replacement row under `rows.replacement`
with its SHA-256, and for each book sentence below the exact TeX.

| | Where | Now | Proposed |
|---|---|---|---|
| P5 | Chapter 20, unequal wells | measured the work of erasing a bit in an asymmetric double well and found values below kT ln 2. | measured the work of erasing a bit in an asymmetric double well. It came out below kT ln 2 when the reset went to the larger well and above it when the reset went to the smaller. |
| P10 | Chapter 20, table, third row | Their average erasure work fell below kT ln 2. | Resetting to the larger well, at a size ratio of two, their slow-limit average work was (0.25±0.07)kT, below kT ln 2. Resetting to the smaller well took more than kT ln 2. |
| P15 | Chapter 20, table, sixth row | They fitted the mean heat to kT ln 2+B/τ, where τ is the allowed time in seconds and B=8.15 kT·s. | They fitted the mean heat of the trials that ended in the chosen well to kT ln 2+B/τ, where τ is the time in seconds given to the tilt and B=8.15 kT·s. |
| P18 | Sources, Gavrilov and Bechhoefer | Average erasure work below kT ln 2 when the two wells are not alike. | Average erasure work below kT ln 2 when the bit is reset to the larger of two unequal wells, and above it when reset to the smaller. |
| P19 | Sources, Bérut, Petrosyan and Ciliberto (2015) | the fit ⟨Q⟩ = kT ln 2 + B/τ with B = 8.15 kT·s | the fit of the mean heat over the trials that end in the chosen well to kT ln 2 + B/τ with B = 8.15 kT·s |

Sentences to add, so that the row's second sentence holds in full:

| | After | Addition |
|---|---|---|
| P8 | "They reported agreement within two standard deviations of the Landauer value." or after the 2.16 sentence | The same paper gives (1.0±0.22)kT for its runs between 300 and 400 kelvins, and that figure is within two of its quoted errors. |
| P9 | "... studied molecular spins at one kelvin." | In their preprint the net work was (1.18±0.33)×10⁻¹⁶ erg per molecule, against kT ln 2 = 0.957×10⁻¹⁶ erg at one kelvin. |
| P22 | Sources, Gaudenzi entry | Read in its preprint, arXiv: 1703.04607, titled "Quantum-enhanced Landauer erasure and storage"; the published version wasn't read. |

With P9 and P10 in the chapter, the row's original second sentence
would be true for every material.

## Recheck

Run `python research/papers/reviews/reset_experiments/verify.py`. It
checks the record against the links, digests, locations and key words
pinned in the script, requires each figure's digits to appear in the
fragment that locates it, recomputes every comparison above from the
printed figures, rebuilds each recorded row from its sentences, compares
row 73g in the ledger with the two recorded rows, and looks for each
book sentence in its present or proposed form. With `--online` it also
fetches the seven files and compares the SHA-256 and each fragment at
its page. The PubMed Central service builds its reply on request and
sometimes answers with an error; the script then reports the failed
fetch and can be run again. `tests/test_reset_experiments_review.py`
holds the passing case and the changes that must fail.

The command exits with status 0 only when neither the row nor the book
prints a sentence the sources do not support as written. Otherwise it
lists them and exits with status 2, so a replay that requires success
cannot close the obligation early. At the base read, commit eade1c5, it
lists s2 and P5, P10, P15, P18 and P19. With the proposed row and the
five proposed sentences in place it lists none.
