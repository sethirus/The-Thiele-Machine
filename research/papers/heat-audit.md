# Rows 73–76 and 84b, clause by clause

This note is the audit HEAT asks for. Each clause of ledger rows 73 to 76,
84 and 84b is listed with the kind of claim it is and the place that checks
it. Every row named here already has its own registered review; this note
checks them against each other and against the sources. The rerun of the
printed simulation is [check_heat.py](check_heat.py). The source passages are
in [heat-sources.md](heat-sources.md).

## Units

- Uncertainty in bits is `log2 t = ln t / ln 2` in the Coq files
  (`PermanentCertificationEntropy.v`, line 126). Rows 74 and 75 count bits.
- Row 73b measures uncertainty in natural logarithms, so each unit lost
  costs kT. One bit is ln 2 natural units, so row 73's floor of kT ln 2 per
  bit is the same statement. Row 73f says the same in words.
- Every experimental figure is quoted in units of kT, with ln 2 ≈ 0.693.
  Dago and Bellon's comparison changes temperature: 0.78 × 0.693 ≈ 0.54 in
  room-temperature units. The book says which temperature it means each time.

## Clauses

| Row | Clause | Kind | Checked by |
|---|---|---|---|
| 73 | A full bit of lost uncertainty in a symmetric memory costs at least kT ln 2 of heat, under the three bath conditions | classical floor, cited (Reeb and Wolf) | the conditions and the floor itself: row 73b |
| 73b | Bath in equilibrium, independent of the memory; the step keeps the even spread; a driver independent and returned. Then heat ≥ kT × drop in natural-log uncertainty | classical premises, proved for finitely many states; quantum form cited (Reeb and Wolf, Section 5.1) with an independent finite proof | `heat_floor_doubly_stochastic`, `heat_floor_bijection`, `heat_floor_driver_*` in `ch20_heat_floor_proof.v`; `HeatTransfer.measured_step`, `spectral_heat` |
| 73c | Leaving out a condition breaks the floor: a crowding step, a prepared spin swapped in, a bath carrying a copy, a driver correlated only with the pair, a bath below absolute zero | counterexamples, one per condition | `driver_step_*`, `driver_resets_the_memory`, `driver_not_apart_from_the_pair`, `bath_and_driver_tell_the_memory` in `ch20_driver_and_exact_reset.v`; `HeatTransfer.reset_controls`, `equal_levels`, `negative_temperature`, `inverted_swap` |
| 73d | No exact reset from a full bath; near resets approach kT ln 2 | equality only in the limit | `no_exact_reset_from_a_full_bath`, `near_reset_floor_tends_to_kT_ln2`, `ThermalSwap.arbitrarily_small` |
| 73e | Applying the proof to a device needs the device to meet the three conditions; Earman and Norton's question | reading, cited (Norton) | no proof needed; source passages in the registered review |
| 73f | Each natural unit lost costs kT; unequal physical alternatives change what a logical erasure loses | units; cited (Maroney; Gavrilov and Bechhoefer) | the units above; the unequal wells under 73g |
| 73g | The three experiments: Jun and colleagues (0.71 ± 0.03) kT; unequal wells below and above kT ln 2; Dago and Bellon's loop below the room-temperature benchmark | experimental figures with their errors | [heat-sources.md](heat-sources.md) B1–B13, and the supplement read on December 19 |
| 74 | A merge of m + k starts into m loses at least log2((m + k)/m) and at least 2k/(m + k) bits; a fair coin between two starts with one finish loses a whole bit | proved, with the case of equality | `uniform_map_second_floor`, `permanent_flip_uniform_entropy_drop`, `nec_f_entropy_bounds_attained`, `merge_pair_removes_a_bit` |
| 75 | Covering every choice of starting chances gives the halving rule; Bennett's rule would allow four starts to one | proved, with the counterexample | `one_premise_three_forms`, `entropy_priced_iff_compression_priced`, `HeatChecks.four_or_eight` |
| 76 | A known start loses no uncertainty, so the floor is zero | proved | `known_state_step_removes_no_entropy`, `known_state_flip_forces_no_heat` |
| 84 | For a velocity-independent regular force the flow preserves area | cited (Liouville) | no proof needed |
| 84b | Norton's dome: the exceptional starts have energy zero and lie on four curves of zero area; off them each start has one motion for all time, and the flow preserves area; two balls can arrive together | proved end to end in Lean | `DomeMotion.exceptional_null`, `unique_motion`, `flow_preserves_area`, `merging_balls`, `norton_dome`; `DomeFlow.dome_flow_area` |

## The printed simulation

Chapter 20 prints a table from its own Langevin model of the bead (six tilt
times, 3,000 paths each), the sampling errors of its last row, and fitted
constants at two time steps. Until December 19 nothing compared the table
with a rerun of [the script](../../scripts/bead_erasure_sim.py).
[check_heat.py](check_heat.py) now reruns it at both time steps with its
default seeds and checks:

- all six rows to three decimals (success rate, heat and work on success);
- the last row's sampling errors 0.023 and 0.011, and its 3,000 paths;
- the fitted constants (0.674 ± 0.015) kT and (0.732 ± 0.016) kT;
- the prose: 82 seconds in all, about 87 percent on the right, 0.026 kT
  left in the bead, and a change of 0.058, which is 3.9 times the first error.

All of them agree. As the script says, sampling errors leave out the error
from discrete time steps and from the model itself. The two fits differ by
nearly four errors, which is the book's own reason for not reading the
fitted constant as a slow-limit floor.

## The experiments against their premises

The proofs are conditional: they apply to a device that meets the three
conditions. Whether a given experiment met them is a question about the
experiment, and the book answers it only as far as the sources go.

- Jun and colleagues: a feedback trap. The book reports the work estimate
  and its error and makes no claim that the trap met the conditions exactly.
  The figure (0.71 ± 0.03) kT lies within one error of ln 2.
- Gavrilov and Bechhoefer: the supplement fixes η = 2 and gives the
  reversible work as ln 2 ± ½ ln η, so one well costs less than kT ln 2 and
  the other more. The printed (0.25 ± 0.07) kT is below ln 2 by more than
  four errors.
- Dago and Bellon: the loop uses the memory's own position, so the
  surroundings do not start independent of the memory. That is the third
  condition failing, and the book reads the result that way. Their figure,
  0.53 kT, lies near 0.54, the floor at the loop's effective temperature.

## Not covered

- The published journal versions of the three papers; the preprints are the
  versions relied on.
- Whether any laboratory device meets the three conditions exactly. That is
  an experimental question (BATH and WORLD), not a proof.

## Reproduce

```sh
python3 research/papers/check_heat.py      # about six minutes
python3 -m pytest -q tests/test_heat_audit.py tests/test_bead_erasure_sim.py
```
