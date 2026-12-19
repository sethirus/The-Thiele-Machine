# HEAT: ledger row 73g against its three experimental sources

Register item HEAT asks for row 73g of `monograph/checks/proof_map.md` to be
reconciled at the sources' own precision, including work versus heat and the
role of feedback. This note checks every passage in the repository that states
a number, error bar, protocol detail, work-or-heat claim or feedback claim for
the three papers below. Read on December 18, 2026, against commit 3afa5ef.

Row 73g in `proof_map.md` (line 226) and the ledger sentence in
`monograph/monograph.tex` (line 5084) are character-for-character identical
once the TeX dollar signs are removed, so one verdict covers both.

## What was read

| Paper | Version read | SHA-256 of the PDF | Extent |
|---|---|---|---|
| Yonggun Jun, Momčilo Gavrilov and John Bechhoefer, "High-precision test of Landauer's principle in a feedback trap" | [arXiv 1408.5089v1](https://arxiv.org/pdf/1408.5089v1), submitted August 16, 2014, the only arXiv version; 7 pages including the supplement | 97e9f107a68554016bafc14700bb879e7f8b1bd8b966741225bc85cece530eb6 | pp. 1–5 in full; supplement p. 6 opening |
| Momčilo Gavrilov and John Bechhoefer, "Erasure without work in an asymmetric, double-well potential" | [arXiv 1607.02458v2](https://arxiv.org/pdf/1607.02458v2), submitted October 17, 2016 (v1 July 8, 2016 not read) | c542249f9a2c8e57f698779bcab39adef73002dbea19ff39741a0ad2663bdd22 | main text pp. 1–4 and reference list p. 5; supplement not read |
| Salambô Dago and Ludovic Bellon, "Fooling the Landauer bound with a demon biased thermal bath" | [arXiv 2602.06560v2](https://arxiv.org/pdf/2602.06560v2), submitted February 23, 2026; v1 (February 6, 2026, SHA-256 2ffb4a5ed7ac3cc144160e847bf6e66b160271b495a0452fbf5123d7a61d1943) compared word by word | c6707fdadbe755a4cc37354e1b26729c6b82f83d42f78ff3b4ddb5eb2fc67a5d | pp. 1–7 in full |

arXiv abstract pages read for version history and journal reference: Jun,
"Phys. Rev. Lett. 113, 190601 (2014)"; Gavrilov and Bechhoefer, "Phys. Rev.
Lett. 117, 200601 (2016)"; Dago and Bellon, no journal reference on arXiv.

Dago and Bellon v1 and v2 differ only in reference numbering, one figure
reference (Fig. 1(c) to Fig. 2(a)), the sign convention written in equation 1
and a factor k in equation 2. Every number and sentence quoted below is the
same in both.

Crossref records (api.crossref.org), used only for bibliographic data:
10.1103/PhysRevLett.113.190601, "High-Precision Test of Landauer's Principle in
a Feedback Trap", PRL 113, 190601, November 4, 2014; 10.1103/PhysRevLett.117.200601,
"Erasure without Work in an Asymmetric Double-Well Potential", PRL 117, 200601,
November 10, 2016; 10.1103/rw6w-bskc, "Shifting Erasure Cost below the Landauer
Bound with a Demon-Biased Thermal Bath", PRL 137, 147101, September 30, 2026.
Crossref holds no abstracts for any of the three.

**Not read.** None of the three published PRL versions. The APS abstract page
for 10.1103/rw6w-bskc returned HTTP 403 and was not retried; a HAL search for
an open copy found nothing. Any difference between a preprint and its
published version is unknown; the book relies on the preprints read.

**Gavrilov and Bechhoefer supplement, read December 19, 2026.** Pages 7–16
of the same v2 file (page 6 is the main text's references). Nothing in it
contradicts B2 or B11. It fixes the size ratio used in the main text: "The
left well is twice as large as the right well (η = 2)" (p. 9, Fig. S2b
caption). It gives the work of the thermodynamically reversible erasure as
ln 2 for the macrostates plus ±½ ln η for the microstates (Eq. S13, p. 11),
so one direction costs less than kT ln 2 and the other more, as B2 and B11
say. For the direct protocol, which never resizes a well, it adds the
irreversibility term ln((η + 1)/(2√η)) (Eqs. S14–S15, p. 11). Its protocol
for the asymmetric bit is "lowering down the barrier, tilting the potential,
raising the barrier, and untilting" (p. 11), the same order noted under B7.

## Where the repository states these claims

| ID | File and line | Claim |
|---|---|---|
| B1 | monograph.tex 3506 | Jun and colleagues used a bead in a trap adjusted according to the bead's observed position; they could run a comparison with the tilt left out. |
| B2 | monograph.tex 3656 | Gavrilov and Bechhoefer (2016) measured the work of erasing a bit in an asymmetric double well; below kT ln 2 when the reset went to the larger well, above it when it went to the smaller. |
| B3 | monograph.tex 3803 | Jun et al. tilted the trap to favor one side; whichever side supplied the bead, the aim was to finish on that side. |
| B4 | monograph.tex 3803 | In the bottom experiment they lowered and raised the barrier without favoring either side; two possible starts still had two possible finishes. |
| B5 | monograph.tex 3803 | Top row: estimate of average work in the slow limit (0.71 ± 0.03) kT, close to 0.693 kT. |
| B6 | monograph.tex 3803 | Bottom row: (0.05 ± 0.03) kT; two quoted error bars include zero. |
| B7 | figs/ch20-well.tex lines 62–68, 72, 136–145 (input at monograph.tex 3805) | The bead drawing for the Jun experiment shows the stages "lower the barrier → tilt → take the tilt away → raise it again", labelled "work in the slow limit: 0.71 kT, give or take 0.03, against 0.693 kT"; no-tilt row "0.05 kT, give or take 0.03". |
| B8 | monograph.tex 3822–3839 | The table "Tilt time / Success rate / Heat out on success / Work in on success", including the row 80 & 0.869 & 0.693 & 0.719; footnote errors 0.023 and 0.011; "Of 3,000 trials about 87 percent finished on the right"; difference 0.026 kT stayed in the bead. |
| B9 | monograph.tex 3841 | Fitted constant (0.674 ± 0.015) kT at 0.5 ms, (0.732 ± 0.016) kT at 0.25 ms; change 0.058 kT, almost four times the first error. |
| B10 | monograph.tex 3868 | Jun et al. (2014) used the same bead trap twice; tilt: slow-limit work (0.71 ± 0.03) kT; no tilt (0.05 ± 0.03) kT, within two quoted errors of zero; compare 0.693 kT. |
| B11 | monograph.tex 3870 | Gavrilov and Bechhoefer (2016) made the two sides physically unequal; larger well, size ratio two, slow-limit average work (0.25 ± 0.07) kT, below kT ln 2; smaller well took more than kT ln 2. |
| B12 | monograph.tex 3871 | Dago and Bellon (2026), in the preprint: full reset of a symmetric memory, average work (0.53 ± 0.005) kT with room temperature for T. |
| B13 | monograph.tex 3871 | Quotation: "the apparent violation observed here originates from a Maxwell demon effectively embedded in the feedback loop." |
| B14 | monograph.tex 3871 | The loop uses information about the memory to drive it. |
| B15 | monograph.tex 3871 | The authors give an effective temperature for the controlled motion about 0.78 times room temperature; 0.78 × 0.693 = 0.54, close to the measured work. |
| L1–L6 | proof_map.md 226 = monograph.tex 5084 | Row 73g, six sentences (quoted in the next table). |
| B16 | monograph.tex 5083 / proof_map.md 225 | Row 73f cites Gavrilov and Bechhoefer for: if the two settings are physically different, erasing the logical label need not remove the same physical uncertainty. |
| B17 | monograph.tex 5562 | "Dago and Bellon (2026) measured reset work with a feedback loop." "In the feedback experiment check which temperature and whose information enter the bill." |
| B18 | monograph.tex 8841 | Sources entry, Dago and Bellon: title, PRL 137, 147101, DOI, preprint arXiv 2602.06560 titled "Fooling the Landauer bound with a demon biased thermal bath"; 0.53 ± 0.005 kT of work; the quotation. |
| B19 | monograph.tex 8853 | Sources entry, Gavrilov and Bechhoefer: title, PRL 117, 200601; below kT ln 2 for the larger well, above for the smaller; read in arXiv 1607.02458 version 2. |
| B20 | monograph.tex 8871 | Sources entry, Jun et al.: title, PRL 113, 190601, arXiv 1408.5089; "Erasure at 0.71 ± 0.03 kT and the control that squashes nothing at 0.05 ± 0.03 kT, in the same trap." |

`monograph/thiele_machine_math_spec.tex` and the papers under
`research/papers/*.tex` do not cite any of the three papers (no match for
Bechhoefer, Gavrilov, Dago, Bellon, "feedback trap" or 0.71). The earlier review
in `research/papers/reviews/reset_experiments/` read the same three preprints;
its PDF digests equal those above.

## Verdicts, claim by claim

J = Jun et al., arXiv 1408.5089v1. G = Gavrilov and Bechhoefer, arXiv
1607.02458v2. D = Dago and Bellon, arXiv 2602.06560v2.

| ID | Supporting text in the source (verbatim) | Location | Verdict |
|---|---|---|---|
| B1 | "The potential is virtual because it is imposed by the feedback loop and is based on the measured position at x̄n, rather than the corresponding (unknown) actual position"; "a camera takes images of 200-nm fluorescent particles"; "Figure 2 shows at right the no-erasure protocol, which differs from the full-erasure protocol only in that there is no tilt." | J p. 2, col. 1; J p. 2, col. 1; J p. 3, col. 1 | matches. The paper says "colloidal particle" (abstract) and "200-nm fluorescent particles", never "bead". |
| B2 | "When the memory is erased by resetting to the larger well (A > 0), the measured work is below kT ln 2; by contrast, it is above the limit when erasing to the smaller well (A < 0)." | G p. 2, "Result" | matches |
| B3 | "the probability that a particle ends up in the right well, regardless of its initial state (left well or right) is unity"; "Full erasure requires a strong tilt of the potential towards the desired well (A = 0.5)." | J p. 3, col. 1; Fig. 2 caption, p. 3 | matches |
| B4 | "In this case, no net erasure of information occurs: the particle has two possible states before and two possible states after the cyclic operation" | J p. 3, col. 1 | matches |
| B5 | Table I: column "Asymptotic work (±0.03)", row "full erasure (p = 1) 0.71"; caption "Work ⟨W⟩ is divided by a factor of kT. The full-erasure value is compatible with ln 2 ≈ 0.693." Method: "To find the asymptotic work, we extrapolate results from finite-τ cycles to infinite cycle times via the expected τ⁻¹ finite-time correction", eq. 3 ⟨W⟩τ/kT = ⟨W⟩∞/kT + aτ⁻¹. | J Table I and caption, p. 4; text before eq. 3, p. 4 | matches. It is **work**, and it is a **slow-limit extrapolation** (the intercept of a fit against 1/τ over 14 degrees of freedom, χ² = 8.2), not a measured slow run. The ±0.03 is printed once in the column head, for both rows. |
| B6 | Table I, "no erasure (p = 0.5) 0.05" under "Asymptotic work (±0.03)". | J Table I, p. 4 | matches. 0.05 − 2 × 0.03 = −0.01, so the two-error interval includes zero; 0.05 is 1.67 errors from zero. |
| B7 | "The cyclic operation has four stages: lower the barrier, tilt, raise the barrier, untilt." Supplement: "… raising the barrier; and, finally, return the potential to its initial form by untilting it." | J p. 3, col. 1; p. 6, "Erasure protocol" | **mismatch in the protocol order.** The drawing removes the tilt before raising the barrier; Jun et al. raise the barrier first and untilt last. The numbers on the drawing match Table I. (The drawing's order is the order of the book's own simulation in `scripts/bead_erasure_sim.py`, whose last stage holds the tilt at zero while the barrier rises.) |
| B8 | Not in any of the three papers. | — | **not from a source; book's own model, reproduced.** See "The simulation table" below. Every entry matches the script's output. |
| B9 | Not in any of the three papers. | — | reproduced from the script (0.6742 ± 0.0154 and 0.7318 ± 0.0155; difference 0.0576 = 3.7 errors). |
| B10 | as B5 and B6; "same trap": J describes one feedback trap running both protocols (pp. 2–3). | J pp. 2–4 | matches; "bead" as in B1. |
| B11 | "the asymptotic work to erase an asymmetric memory to the larger well is 0.25 ± 0.07, significantly below ln 2"; "From the finite cycle times, we estimate work in an arbitrarily slow limit, as the y-axis intercept."; "The ratio between the number of microstates in the two wells is controlled by the asymmetry parameter η ≥ 1. For η = 1 the potential is symmetric and for η > 1 the right-hand well is larger"; Fig. 2a is "erasure to the larger well (η = 2)"; smaller well: "it is above the limit when erasing to the smaller well (A < 0)". | G p. 2, "Result" and "Virtual potential" | matches. Work, slow-limit (y-intercept) extrapolation. "Size ratio" is the paper's η, defined as a ratio of numbers of microstates; the trap is virtual (feedback), so "physically unequal" means unequal well extents in the imposed potential. The value is for the paper's reversible protocol (Fig. 1); the second protocol (Fig. 3) needed more work (Fig. 4). |
| B12 | Fig. 2 caption: "For h = 0.17 (blue), 1-bit erasures – on the cooled down system – require on average 78% of the Landauer bound (dashed blue vertical line): ⟨W⟩ = 0.53 ± 0.005 and ⟨Q⟩ = 0.54 ± 0.02." Units: "we use … kB T0 as the unit energy, and T0 as the unit temperature"; "room temperature T0 = 300 K". Full reset: "Any initial condition end in logical state 0." Symmetric: "UD(x, x1) = ½(\|x\| − x1)²". | D Fig. 2 caption, p. 3; p. 2, col. 1; p. 1, col. 1; Fig. 2 caption; p. 2 | matches. Note that the same paper's text says "⟨W⟩ ≈ ⟨Q⟩ ≈ 0.54 = 0.78 L0" (p. 3, col. 1) and "beaten by 22%"; the caption's 0.53 is 23.5% below ln 2. |
| B13 | "The apparent violation observed here originates from a Maxwell demon effectively embedded in the feedback loop, exploiting information stored during the threshold delay." | D p. 5, Conclusion | matches as a truncated quotation; the source sentence continues after the comma. |
| B14 | "This is achieved by dynamically changing the sign of x1 each time the cantilever crosses the midpoint x = 0"; "we introduce a feedback bias via a comparator with hysteresis. The potential switches … when x > h, and conversely … when x < −h"; "the feedback 'remembers' which well the system occupied previously and applies hysteresis accordingly when switching the potential." | D p. 2, col. 2; p. 5, Conclusion | matches. The source attributes the sub-Landauer cost to the **hysteresis** (the stored information about the previous well), not to feedback as such: with h = 0 the same feedback-generated double well needs "on average the Landauer bound for the work and for the heat" (p. 2, last line). |
| B15 | "Teff is a weighted average of the kinetic temperature during the procedure" (eq. 6); "Leff = 0.54 = 0.78 L0 for h = 0.17" (eq. 7); "a = 0.98 ± 0.02 and b = 0.64 ± 0.08 for h = 0.17 (with Teff = 0.78 T0)"; kinetic temperature "T = ⟨ẋ²⟩". | D p. 4, eq. 6–7; p. 5, "Finite time erasures"; Fig. 3 caption | matches. 0.78 × ln 2 = 0.5407. No uncertainty is given for 0.78 or for Leff. The measured 0.53 ± 0.005 lies 2.1 of its quoted errors below 0.5407. "Effective temperature" is a weighted average of the cantilever's kinetic temperature (velocity variance) under the hysteretic feedback, during the merging stage; for t > τ "the system thermalizes with the bath" (p. 4). |
| L1 | "Jun, Gavrilov and Bechhoefer's slow bead reset gave a slow-limit average work estimate of (0.71±0.03)kT, near kT ln 2." — as B5. | J Table I, p. 4 | matches (work; extrapolated; "bead" is the book's word for a 200-nm fluorescent particle). |
| L2 | "The chapter compares glass beads, magnetic bits and molecular spins, with the reported error for each figure that has one." | chapter, lines 3868–3871 | matches for the three papers here: the chapter prints 0.71 ± 0.03, 0.05 ± 0.03, 0.25 ± 0.07 and 0.53 ± 0.005 with their errors; 0.78 and 0.54 have no error in D. (Hong, Bérut and Gaudenzi not re-checked here.) |
| L3 | "With unequal wells a reset to the larger well gave a smaller work figure and a reset to the smaller well a larger one." — as B2. | G p. 2 | matches |
| L4 | "Dago and Bellon's feedback loop used information about the memory." — as B14. | D pp. 2, 5 | matches; see B14 on hysteresis. |
| L5 | "Their reported work lay below the room-temperature benchmark and near the floor at the loop's effective temperature." — as B12, B15. | D Fig. 2 caption; eq. 7 | **wording mismatch, small.** The numbers hold (0.53 < 0.693; 0.53 vs 0.54). But the effective temperature in D is the memory's: "enables its operation at an effective temperature, Teff" (p. 5), a weighted average of the cantilever's kinetic temperature, not a temperature of the loop. The chapter (line 3871) already says "for the controlled motion". |
| L6 | "In the laboratory reports I found, the payment measured was heat or work." | J p. 3 (work by Sekimoto's formula, eq. 2); G p. 2 ("we estimate work values"); D p. 3 ("our experimental platform is the only one in the field to offer an independent measurement of the work and heat distributions") | matches for these three. J and G report work only, computed from the trajectory and the imposed potential: J p. 1 says the method "does not rely on measuring the minute amounts of heat (≈ 10⁻²¹ J)". D reports both work and heat, equal on average. |
| B16 | G p. 1: "the average work to erase a one-bit memory can be less than kT ln 2, if the volume in phase space corresponding to each state is different"; p. 3, eq. 1, ⟨W⟩/kT = ln 2 ± ½ ln η. | G pp. 1, 3 | matches as a citation; the heat-floor reading is marked as the author's. |
| B17 | D: "⟨W⟩ = 0.53 ± 0.005 and ⟨Q⟩ = 0.54 ± 0.02". | D Fig. 2 caption | matches; D also measured heat. |
| B18 | D v2 title p. 1; Crossref for the published title, volume, article number. 0.53 ± 0.005 and quotation as B12, B13. | D p. 1, p. 3, p. 5 | matches. The entry does not say which arXiv version was read; v1 and v2 agree on every passage used. |
| B19 | G abstract: "Using a feedback trap, we find that the average work to erase can be less than kT ln 2"; p. 2 as B2. Title in Crossref matches the entry. | G pp. 1–2 | matches |
| B20 | J Table I as B5, B6. Title matches Crossref. | J p. 4 | matches. The entry omits that both figures are asymptotic (extrapolated) **work**. |

## The simulation table (B8, B9)

The table at `monograph.tex` lines 3822–3835 is not taken from any of the three
papers. The surrounding text says so: "The shape and timings are choices in my
model. The people in the laboratory measured a bead; I computed paths." Its
columns are the model's tilt time in seconds, the fraction of 3,000 simulated
paths ending right of the middle, and the mean heat out and mean work in over
those successful paths, in kT. Jun et al.'s Table I has different columns:
asymptotic work, scale time a, and χ² for ν = 14.

`scripts/bead_erasure_sim.py` (default settings: 3,000 paths, time step
0.5 ms, seeds 21–26) was run unchanged and reproduces every entry:

| Tilt time (s) | Success | Heat on success (± s.e.) | Work on success (± s.e.) | Successes |
|---|---|---|---|---|
| 2 | 0.909 | 2.5169 ± 0.0516 | 2.5009 ± 0.0475 | 2727 |
| 5 | 0.916 | 1.4663 ± 0.0346 | 1.4897 ± 0.0283 | 2748 |
| 10 | 0.9127 | 1.0728 ± 0.0299 | 1.0951 ± 0.0202 | 2738 |
| 20 | 0.899 | 0.8301 ± 0.0261 | 0.9073 ± 0.0153 | 2697 |
| 40 | 0.8927 | 0.7730 ± 0.0250 | 0.7822 ± 0.0123 | 2678 |
| 80 | 0.869 | 0.6932 ± 0.0230 | 0.7192 ± 0.0108 | 2607 |

So "80 & 0.869 & 0.693 & 0.719" is 2607/3000 = 0.869, heat 0.6932 and work
0.7192; the footnote errors 0.023 and 0.011 match; "about 87 percent" matches;
the 0.026 difference equals the mean stored-energy change on successes, 0.0261,
whose sampling error is 0.021. The 0.693 in that row is a simulated heat that
happens to round to ln 2; it is not the paper's ln 2. The six-point fits give
0.6742 ± 0.0154 (0.5 ms) and, rerun with `--dt 2.5e-4`, 0.7318 ± 0.0155 (0.25 ms).

The model's protocol differs from Jun et al.'s: barrier 8 kT here against 13 kT
there (J p. 3), and the tilt is removed before the barrier is raised here,
whereas J raises the barrier and then untilts.

## Mismatches and proposed wording (not applied)

1. **Figure `monograph/figs/ch20-well.tex` (B7).** Stage order. Jun et al.:
   "lower the barrier, tilt, raise the barrier, untilt" (J p. 3). Either
   reorder the top row's arrows to "lower the barrier → tilt → raise it again →
   take the tilt away", or add to the caption: "The drawing follows my
   simulation's order. Jun and colleagues raised the barrier before taking the
   tilt away."
2. **Row 73g, fifth sentence (L5), in `proof_map.md` line 226 and
   `monograph.tex` line 5084.** Replace "near the floor at the loop's effective
   temperature" with "near the floor at the effective temperature that the
   loop's hysteresis gave the memory's motion".

Precision notes, not mismatches:

* Row 73g, fourth sentence (L4) and chapter line 3871 (B14): the source credits
  the hysteresis, the loop's memory of the previous well, not feedback alone;
  with h = 0 the same loop needed the Landauer bound. Optional wording for line
  3871: "The loop switches the trap with a delay that depends on which well the
  memory was in, so it carries information about the memory."
* The Jun and Gavrilov–Bechhoefer traps are also feedback loops driven by the
  measured position (J p. 2; G p. 1). The book's independence check at line
  3871 applies to them too, though neither paper reports a sub-Landauer cost
  for a symmetric well.
* Chapter line 3871 and Sources line 8841 could say which preprint version was
  read (v2, February 23, 2026; v1 agrees on every passage used), and could note
  that D also measured heat, (0.54 ± 0.02) kT.
* Sources line 8871 (B20) could read: "Asymptotic erasure work 0.71 ± 0.03 kT,
  extrapolated to slow cycles, and 0.05 ± 0.03 kT for the control that
  squashes nothing, in the same trap."
* D's own text gives 0.54 (p. 3) where its caption gives 0.53 ± 0.005; the book
  uses the caption figure and the arithmetic 0.53 < 0.54 is close, at 2.1
  quoted errors.
