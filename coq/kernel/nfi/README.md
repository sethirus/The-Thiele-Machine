# kernel/nfi

No Free Insight and its pricing. The certification-system record, the
floor for any substrate, why the toll holds on finite machines, how large the
bill is, what a window can and cannot price, the record kept beside any base,
and what a holder who can save and restore can do. The No Free Insight entries of
the top-level README's [What's in this repository](../../../README.md#whats-in-this-repository) list point
into this directory.

## The floor

| File | Purpose |
|---|---|
| `UniversalCertificationCost.v` | The `CertificationSystem` record and No Free Insight for any substrate (`universal_nfi_any_substrate`); a simulating certification system over a host certifies there too (`host_represents_simulating_cert_system`) |
| `QuantitativeNoFI.v` | From one to k: a system whose certification needs a threshold of witness pays at least that threshold (`universal_nfi_quantitative`) |
| `HonestCostTracking.v` | A cost record without A2 admits free forgery; A2 is a strict restriction (`honest_cost_tracking_strict_restriction`, `free_forgery_violates_A2`) |
| `CommitmentPredicateAdequacy.v` | The substitution test: which charge predicates keep the certification floor, and the exact-pricing characterization (`exact_commitment_pricing_characterization`) |
| `CommitmentVsErasure.v` | With trust held fixed, commitment cost does not reduce to erasure cost (`commitment_cost_not_reducible_to_erasure_cost`) |
| `StructuralUndecidability.v` | The diagonal over any substrate with a recursion theorem (`structural_shortcut_undecidable`) |
| `DecisionTreeBound.v` | A binary decision tree has at most two to the depth leaves, and the rounded logarithm bounds |

## Why the toll holds on finite machines

| File | Purpose |
|---|---|
| `PermanentCertification.v` | On a finite machine a certificate that is never revoked is switched on only by a merging step (`permanent_flip_is_not_injective`); pricing merges gives A2 (`a2_from_merging_price_and_permanence`); each premise is needed |
| `PermanentRecordPricing.v` | The bill's size (`permanent_flips_log_bound`) and which flips a finite machine must pay for (`forced_priced_iff_merges`, `flip_merges_or_revokes`, `forced_price_without_permanent_record`) |
| `PermanentCertificationEntropy.v` | The same bound in Shannon entropy, and heat under the named premise `landauer_heat` (`permanent_flip_heat_floor`, `known_state_flip_forces_no_heat`) |
| `FiniteCertMachine.v` | An eight-state machine that meets both premises as theorems (`fin_a2_from_merging_price`) |
| `PricingOnePremise.v` | The three roads to the toll (merge pricing, halving and entropy pricing) are one premise (`entropy_drop_le_log_fibre`, `step_no_pileup_entropy_invariant`) |
| `PricingPhysicsTarget.v`, `PricingPhysicsAudit.v` | A ledger has no intrinsic joule value (`mu_has_no_intrinsic_joule_value`); a chosen scale is a premise (`calibrated_mu_landauer_energy`) |

## Windows and narrowing

| File | Purpose |
|---|---|
| `ShadowPricing.v` | No price computed from a window that confuses a certifying and a non-certifying step meets the floor without overcharging (`shadow_cannot_price_exactly`); a window showing the reading prices exactly |
| `KnowledgeNarrowing.v` | A machine's own spread of states shrinks only at a price (`run_narrowing_priced_log`); an observer's knowledge can shrink for free (`observer_narrowing_can_be_free`); wiping the display costs (`wipe_costs_at_least_one`) |
| `KnowledgeNarrowingIncremental.v`, `KnowledgeNarrowingMinimal.v` | The incremental reading of narrowing, and the smallest machine that narrows for free (`no_free_incremental_narrowing_below_three`) |

## The record beside any base

| File | Purpose |
|---|---|
| `ShadowLift.v` | Any machine that steps, with a two-point record and a ledger beside it, is a Thiele machine once it reaches the event from a start (`lift_is_thiele`); no function of the base state gives the record or the ledger, and no verifier reading the base transcript decides whether the record was raised (`lift_record_independent`, `lift_ledger_independent`, `lift_no_verifier`); forgetting record and ledger gives back the base run (`lift_shadow`); a record written into the base state is lowered or printed by one added free rule (`encoded_record_not_thiele`), and the lifted record survives every added rule (`lift_survives_added_rules`) |
| `ShadowTuring.v` | The kernel's Turing-machine model as a base: every table lifts (`tm_lift_is_thiele`), and a record kept in the configuration is rubbed out or printed by one added table entry (`tm_record_not_held`, `tm_checked_rubbed_out`, `tm_checked_printed_unchecked`) |
| `TuringComplete.v` | What it means for a Thiele machine to compute a function, and every Turing machine's function computed by one: the tick lift is a Thiele machine (`tick_lift_is_thiele`) that stops on an input exactly when the Turing machine halts, after the same number of ticks and with the same tape (`tick_lift_computes`, `turing_complete`); when a stop stays and can be told, computing by the first stop equals computing by a kept answer (`computes_iff_kept`), and the tick lift's stop stays (`tick_stop_permanent`, `tick_lift_computes_kept`) |
| `ShadowBridge.v` | For a deterministic base, the premise of the kernel's honest latch gives the latch and the lift together (`det_lift_and_latch`); a base that keeps its own running total in finitely many states has every move free (`own_price_via_nec_f`) |
| `PreorderShadow.v` | The same theorems for a record in any preorder (`preorder_lift_is_thiele`, `preorder_collision`, `preorder_no_verifier`, `preorder_lift_shadow`), with the checklist, join and jump instances (`checklist_lift_is_thiele`, `join_lift_is_thiele`, `jump_lift_is_thiele`) and the record of any order written into the base state (`encoded_order_record_not_thiele`) |
| `PreorderTuring.v` | Every Turing machine lifts over a checklist of claims and over any preorder with a floor (`tm_checklist_lift_is_thiele`, `tm_jump_lift_is_thiele`); a record of any order kept in the configuration is lowered or printed by one added table entry (`tm_order_record_lowered`, `tm_order_record_printed`) |
| `RecordPoints.v` | How many two-point records a finite order needs: the height under a strict map (`height_iff_strict_latches`), separating up-sets under an order-embedding (`embeds_iff_separating_upsets`), and the bound on the strict raises of any run (`raises_bounded_by_height`, `preorder_lift_raises_bounded`) |

These files separate no computable functions: a lift computes what its base
computes.

## Save and restore

| File | Purpose |
|---|---|
| `Rewind.v` | A holder who can save and restore a base passes through the end of every continuation in one run (`rewind_all`, `rewind_sees_exactly_reachable`) and shows both answers of any reading of the base state exactly when both are still reachable (`base_equivocation_iff`); a three-state point kept beside the base is not moved by restore (`base_moves_keep_point`), never shows two answers (`no_two_answers`) and gates a procedure at most once (`at_most_once`, `otm_one_secret`) |
| `RewindGeneral.v` | A requirement never to pass through all of a list of states in one history holds against the rewinding holder exactly when one of them is unreachable (`rewind_safe_iff_vacuous`); what a record's own update preserves, every run preserves (`kept_gate_invariant`); the write-once register and a row of latches (`first_decide_wins`, `cups_at_most_k`); a holder who restores the whole state, record included, shows both answers (`whole_machine_restored_equivocates`) |

The point sits outside the restorable state by construction: the holder's
moves are the base moves, a read and a closing. The theorems say what follows
from that, not that any device has it.

## Cost frameworks

| File | Purpose |
|---|---|
| `CostSemanticsComparison.v` | The ledger as a writer; A2 as the potential method (`a2_iff_nonnegative_amortized_cost`, `nfi_by_potential`) |
| `CostFrameworks.v` | Graded monads, amortized analysis, and the flip count against the cost (`a2_and_aara_iff_exact`, `flips_le_cost`) |

These files establish local correspondences, not embeddings of the cited
cost calculi.

## Imports

`foundation/` for substrates, the record-carrying machine definitions, the
definition over any order and the member predicate.
