"""Fresh Coq replay of the memory, pricing and motion arguments."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
LOAD = ["-Q", "Kernel", "Kernel", "-Q", "Minimal", "Minimal"]
SOURCES = {f"Kernel/{name}.v": f"coq/kernel/{folder}/{name}.v" for folder, names in (
    ("nfi", ("UniversalCertificationCost", "CommitmentVsErasure", "PermanentCertification",
             "PermanentRecordPricing", "PermanentCertificationEntropy", "PricingOnePremise",
             "FiniteCertMachine")),
    ("foundation", ("NecFSqueeze", "NecFEntropyTight")),
) for name in names}
SOURCES.update({f"Minimal/{name}.v": f"minimal/{name}.v"
                for name in ("StepLaw", "Recurrence", "NoisyChairs")})
SOURCES.update({f"{name}.v": f"monograph/checks/{name}.v" for name in (
    "ch00_free_alone", "ch00_free_room", "ch00_free_loopholes", "ch21_still_possible", "ch20_heat_floor_proof",
    "ch20_driver_and_exact_reset", "ch20_near_reset", "ch20_uniform_piles", "ch20_every_scale",
    "ch20_walker", "ch20_newton")})
SOURCES["WholeStep.v"] = "research/frame/WholeStep.v"
SOURCES["SmallPiles.v"] = "research/frame/SmallPiles.v"
SOURCES["HeatChecks.v"] = "research/frame/HeatChecks.v"
SOURCES["NoisyVisits.v"] = "research/frame/NoisyVisits.v"
SOURCES["QuantumVisits.v"] = "research/frame/QuantumVisits.v"
SOURCES["HeatTransfer.v"] = "research/frame/HeatTransfer.v"
EXAMPLES = {f"monograph/checks/ch20_{name}.py": "failures: 0 []" for name in ("heat", "heat_floor")}


def proofs(module, names):
    return {module + "." + name for name in names.split()}


def bits(names):
    return proofs("Kernel.PermanentCertificationEntropy", names)


def device(names):
    return proofs("ch20_every_scale", names)


def cases(names):
    return proofs("HeatChecks", names)


ROOM = proofs("ch00_free_room", """a_pile_lands_on_as_many_outside_states_as_it_had
    k_ways_need_k_times_the_room the_outside_grows_by_exactly_what_it_did_not_hold
    shutting_both_roads_doubles_the_outside the_outside_needs_twice_the_room""")
COIN = proofs("ch00_free_loopholes", """h1_the_coin_is_one_to_one_on_spreads
    h1_the_coin_keeps_shut_shut_and_loses_no_chance h1_the_coin_does_not_keep_the_even_spread_even
    h1_after_n_steps_it_is_still_open_with_chance_one_in_two_to_the_n""")
BLANKS = proofs("ch21_still_possible", """settling_takes_settled_bits any_settling_takes_a_whole_bit
    and_that_many_are_enough five_to_two the_pairs_fit_under_their_shadow""")
HEAT = proofs("ch20_heat_floor_proof.HeatFloorProof", """heat_floor_doubly_stochastic
    heat_floor_bijection heat_floor_driver_doubly_stochastic heat_floor_driver_bijection
    support_count column_budget memory_support bath_support driver_support""")
# The quantum reduction now has its own proof. Attribution and device
# eligibility remain with SOURCES and BATH respectively.
RESET = proofs("ch20_driver_and_exact_reset.ExactReset", """
    wrong_finish_floor one_to_one_cannot_reset no_exact_reset_from_a_full_bath""")
LIMIT = (proofs("ch20_near_reset.NearReset", """
    near_reset_erases_less_than_a_bit near_reset_floor_tends_to_kT_ln2""")
         | proofs("ch20_near_reset.ThermalSwap", "swap_error arbitrarily_small"))
RAISE = bits("permanent_flip_uniform_entropy_drop merge_pair_removes_a_bit permanent_flip_spread_loses_a_bit")
PRICING = (proofs("Kernel.PricingOnePremise", """
    worst_case_entropy_drop entropy_priced_iff_compression_priced
    merging_priced_iff_pair_entropy one_premise_three_forms""") | cases("one_box_price four_or_eight"))
KNOWN = bits("known_state_step_removes_no_entropy known_state_flip_forces_no_heat")
POSITIVE = bits("permanent_flip_full_support_entropy_drop_positive")
INPUT = device("some_input_pays fixed_device") | cases("unequal_costs step_accounting_invariant")
FENCE = device("coarse_merges_nothing returns_or_fresh every_scale")
WALK = proofs("ch20_walker", "mean_tick ln_ratio_ge_2v heat_time_twice walker_distance")
SPEC = "X:thiele_machine_math_spec:spec:"
WHOLE = (proofs("WholeStep", "undo_keeps_distinctions unitary_distinctions whole_and_display no_common_return")
         | proofs("ch00_free_alone", """alone_and_able_to_lose_it_shuts_for_nothing
            alone_and_losing_nothing_it_never_shuts the_forgotten_road_is_kept_outside"""))
EXAMPLES["monograph/checks/ch00_free_alone.py"] = "failures: 0"
CLAIMS = {
    "L-P19": WHOLE | proofs("ch20_newton", "newton_never_forgets_locally newton_never_merges"),
    "X:thiele_machine_math_spec:remark-after-spec:run-count": WHOLE | HEAT | KNOWN,
    "L-74": RAISE | {"ch20_uniform_piles.uniform_map_second_floor",
                     "Kernel.NecFEntropyTight.nec_f_entropy_bounds_attained"},
    "L-75": PRICING,
    "L-76": KNOWN,
    "L-77": POSITIVE,
    "L-79": INPUT,
    "L-80": FENCE,
    "L-81": WALK,
    "L-83": proofs("ch20_newton", """the_dome_merges the_dome_force_has_no_bound_near_the_top
        resting_is_a_motion rising_is_a_motion the_roads_are_apart_before_T from_T_on_the_roads_are_one"""),
    "L-86": ROOM,
    "L-89": COIN | cases("coin_spreads"),
    "L-107a": BLANKS | proofs("ch21_still_possible", "a_reading_by_the_counts_is_the_log monotone_additive_is_log"),
    "L-114d": ROOM | HEAT | RAISE | {"Minimal.NoisyChairs.noisy_chairs"},
    SPEC + "any-spread": POSITIVE,
    SPEC + "known-state": KNOWN,
    SPEC + "log-line": cases("even_unique gap_zero"),
    SPEC + "per-state": bits("""entropy_drop_as_point_sum entropy_drop_term_nonneg entropy_drop_nonneg
                            step_entropy_invariant_if_injective""") | cases("contribution four_card_map"),
    SPEC + "three-roads": PRICING,
    SPEC + "some-input": INPUT,
    SPEC + "newcomer": KNOWN | cases("newcomer newcomer_loss step_accounting_invariant"),
    SPEC + "every-scale": FENCE,
    SPEC + "walker": WALK,
}
CLAIMS[SPEC + "settlement-counts"] = CLAIMS["L-107a"]
CLAIMS[SPEC + "raise-bits"] = CLAIMS["L-74"] | proofs("SmallPiles", "pile_preimage equal_second")
CLAIMS[SPEC + "noisy"] = proofs("NoisyVisits", """
    closed_finite even_step step_order_invariant collision_contract stationary_closed""")
CLAIMS[SPEC + "leaky-answer"] = proofs("NoisyVisits", "leaky_bound leaky_attained")
# Part (a) also requires the L-91 finite-unitary replay in check_closure.
CLAIMS[SPEC + "quantum"] = proofs("QuantumVisits", "ladder_unitary ladder_entry channel_support")
EXAMPLES["research/frame/heat_examples.py"] = "Heat coordinates and scales checked"
COORDINATES = proofs("HeatTransfer", "measured_step spectral_heat step_heat_order_invariant")
DRIVER = proofs("ch20_driver_and_exact_reset.DriverControl", """
    driver_step_undoes_itself driver_step_one_to_one driver_step_keeps_bath_and_driver
    driver_moves_no_heat driver_resets_the_memory driver_apart_from_each
    driver_not_apart_from_the_pair bath_and_driver_tell_the_memory""")
CONTROLS = DRIVER | proofs("HeatTransfer", """
    negative_temperature reset_controls driver_slots equal_levels inverted_swap""")
UNITS = proofs("HeatTransfer", "entropy_units step_entropy_limit heat_limit price_in_heat")
CLAIMS["L-73b"] = HEAT | COORDINATES
CLAIMS["L-73c"] = CONTROLS
CLAIMS["L-73d"] = HEAT | RESET | LIMIT | COORDINATES
CLAIMS[SPEC + "thermal-floor"] = CLAIMS["L-73b"] | CLAIMS["L-73d"]
CLAIMS[SPEC + "raise-heat"] = UNITS | CLAIMS["L-74"] | POSITIVE | CLAIMS[SPEC + "thermal-floor"]
NAMES = sorted(RESET | LIMIT | set.union(*CLAIMS.values()))


def query():
    modules = [f[:-2].replace("/", ".") for f in SOURCES]
    return ("Require " + " ".join(modules) + ".\n" +
            "".join(f"Print Assumptions {name}.\n" for name in NAMES))

# Exact Coq 8.18 reports. In particular, the infinite-fence case
# uses excluded middle while the original finite proof does not.
PURE = (DRIVER | proofs("HeatTransfer", "reset_controls driver_slots") | WHOLE | {"SmallPiles.pile_preimage"} | ROOM | COIN | RESET | BLANKS | cases("four_or_eight newcomer")
        | device("coarse_merges_nothing some_input_pays") | {"Minimal.NoisyChairs.noisy_chairs"})
CLASSIC = device("returns_or_fresh every_scale")
BASE = {"ClassicalDedekindReals.sig_forall_dec", "FunctionalExtensionality.functional_extensionality_dep"}
REAL = BASE | {"ClassicalDedekindReals.sig_not_dec"}
FULL = REAL | {"Classical_Prop.classic"}
BASIC = (cases("coin_spreads")
         | proofs("ch20_heat_floor_proof.HeatFloorProof", "column_budget memory_support support_count")
         | proofs("ch20_newton", "from_T_on_the_roads_are_one the_roads_are_apart_before_T"))
CONSTRUCTIVE = (proofs("ch20_heat_floor_proof.HeatFloorProof", "bath_support")
                | proofs("ch20_newton", """resting_is_a_motion rising_is_a_motion
                          the_dome_force_has_no_bound_near_the_top the_dome_merges"""))


def allowed(name):
    # Arbitrary sets use classical membership decisions to take finite unions.
    if name in proofs("HeatTransfer", "spectral_heat measured_step"):
        base = FULL if name == "HeatTransfer.spectral_heat" else BASE | {"Classical_Prop.classic"}
        return base | {"Description.constructive_definite_description"}
    if name in (proofs("NoisyVisits", "closed_finite collision_contract leaky_attained stationary_closed")
                | proofs("QuantumVisits", "ladder_entry channel_support")):
        base = FULL if name == "NoisyVisits.stationary_closed" else BASE | {"Classical_Prop.classic"}
        return base | {"Description.constructive_definite_description"}
    if name in {"NoisyVisits.leaky_bound", "QuantumVisits.ladder_unitary"}:
        return BASE
    if name in PURE:
        return set()
    if name in CLASSIC:
        return {"Classical_Prop.classic"}
    if name in BASIC:
        return BASE
    if name in CONSTRUCTIVE:
        return REAL
    return FULL


def verify(output):
    prelude, *blocks = re.split(r"(?m)^(?=Closed under the global context$|Axioms:$)", output)
    if prelude or len(blocks) != len(NAMES):
        raise ValueError("Missing or unexpected thermal proof report")
    for name, block in zip(NAMES, blocks, strict=True):
        expected = allowed(name)
        if expected:
            found = [line.split()[0].rstrip(":") for line in block.splitlines()[1:]
                     if line and not line[0].isspace()]
            if not block.startswith("Axioms:\n") or sorted(found) != sorted(expected):
                raise ValueError(f"Changed assumptions in {name}: {found}")
        elif block != "Closed under the global context\n":
            raise ValueError(f"Unexpected assumptions in {name}")

def replay():
    with tempfile.TemporaryDirectory(prefix="thermal-") as work:
        room = Path(work)
        (room / "Kernel").mkdir()
        (room / "Minimal").mkdir()
        for target, source in SOURCES.items():
            (room / target).write_bytes((ROOT / source).read_bytes())
            subprocess.run(["coqc", "-q", *LOAD, target], cwd=room,
                           check=True, stdout=subprocess.DEVNULL)
        (room / "Reports.v").write_text(query())
        verify(subprocess.check_output(["coqc", "-q", *LOAD, "Reports.v"], cwd=room, text=True))
        subprocess.run(["coqchk", "-silent", "-bytecode-compiler", "yes", *LOAD, "Reports"],
                       cwd=room, check=True)
        for example, expected in EXAMPLES.items():
            lines = subprocess.check_output([sys.executable, str(ROOT / example)],
                                            cwd=room, text=True).splitlines()
            if not lines or lines[-1] != expected:
                raise ValueError(f"Unexpected output from {example}")
    return sorted(CLAIMS)


if __name__ == "__main__":
    print(*replay(), sep="\n")
