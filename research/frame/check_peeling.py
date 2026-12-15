"""Replay history, counter and receipt claims in one clean Coq build."""
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
LOAD = ["-Q", "Kernel", "Kernel"]
SOURCES = {f"Kernel/{name}.v": f"coq/kernel/{folder}/{name}.v" for folder, files in (
    ("nfi", ("UniversalCertificationCost", "CommitmentVsErasure", "PermanentCertification",
             "CostSemanticsComparison", "PermanentRecordPricing", "FiniteCertMachine")),
    ("foundation", ("NecFRepeat", "NecFFloor", "NecFCounter")),
) for name in files}
SOURCES.update({
    "ObservationPolicy.v": "coq/kernel/frontier/ObservationPolicy.v",
    "KeptDistinction.v": "minimal/KeptDistinction.v",
})
SOURCES.update({name + ".v": f"monograph/checks/{name}.v" for name in (
    "ch00_the_point", "ch00_free_trilemma", "ch00_free_room",
    "ch16_the_next_level", "ch21_receipts")})
SOURCES["HistoryChecks.v"] = "research/frame/HistoryChecks.v"
EXAMPLES = [f"monograph/checks/{name}.py" for name in (
    "ch00_free_trilemma", "ch00_free_room", "ch21_keeping")]


def names(module, results):
    return {module + "." + result for result in results.split()}


def extra(results):
    return names("HistoryChecks", results)


def histories(results):
    return names("ch16_the_next_level.InsideSpace", results)


def orbit(results):
    return names("Kernel.NecFRepeat", results)


def room(results):
    return names("ch00_free_room", results)


def whole(results):
    return names("ch00_free_trilemma", results)


ROWS = {
    "87": whole("settled_lands_somewhere_new settled_needs_endless_room the_trilemma") |
          names("ch00_the_point", "a_finite_part_leaves_the_endlessness_outside"),
    "94": extra("length_saved cannot_return") | names("ObservationPolicy",
          "retained_history_recovers_previous_state retained_history_step_injective "
          "history_simulates_observed_step"),
    "94a": histories("settled_is_isolated nothing_above round_one_is_not_standing_alone"),
    "94b": histories("peel round_of_removal gone_after left_until"),
    "94c": histories("line_of_the_ones_below"),
    "94d": histories("count_to_horizon history_begins_with_a_stretch stretch_begins_a_history "
                     "count_to_horizon_several history_begins_with_a_stretch_several "
                     "stretch_begins_a_history_several beginnings_several_at_most "
                     "count_beginnings_several cup_count_is_a_history cup_beginnings_at_most "
                     "cup_count_exact cup_count_is_a_history_one cup_beginnings_one_at_most "
                     "cup_count_one_exact"),
    "94e": histories("cell_nothing_stands_alone cell_never_peels"),
    "94f": names("ch16_the_next_level", "the_next_level_steps_only_on_a_point "
                 "LevelUp.steps_only_on_a_settled_point "
                     "InsideSpace.settled_is_isolated"),
    "95": orbit("nec_f_orbit_merges_visited") | extra("blank_or_written") |
          names("KeptDistinction", "write_is_a_merge four_state_escape_fails"),
    "99": names("ch21_receipts", "receipts_cover_merges"),
    "100": extra("eight_exact eight_rises") | names("Kernel.FiniteCertMachine",
           "fin_finite fin_permanent fnext_injective fin_fiber_bound fcertify_merges "
           "fjump_merges fin_a2_from_compression_price") | room("the_price_is_the_least_digits_of_room"),
    "101": room("room_factor_is_the_biggest_pile digits_are_the_halvings_of_the_biggest_pile"),
    "102": extra("finite_counter empty_counter") |
           names("Kernel.NecFCounter", "nec_f_finite_counter_charges_nothing"),
    "104": orbit("nec_f_orbit_merges_visited nec_f_repeat_merges_visited nec_f_closed_merges_visited "
                 "nec_f_word_merges_visited nec_f_outside_moves_no_merge") |
           whole("a_schedule_left_out_settles_one_run the_schedule_run_forgets_along_itself "
                 "the_clock_is_an_endless_outside settled_lands_somewhere_new"),
    "105": extra("calibration") | names("ObservationPolicy", "calibrated_model_exists_iff_positive_cost"),
}
SPEC = {
    "write-once": ROWS["95"] | names("KeptDistinction",
                  "shift_bijective shift_raises_and_keeps shift_never_returns"),
    "write-partial": extra("partial"),
    "history": ROWS["94"],
    "peeling": ROWS["94a"] | ROWS["94b"] | ROWS["94e"] | ROWS["94f"],
    "cup-prefixes": ROWS["94c"] | ROWS["94d"],
    "calibrated": ROWS["105"],
    "receipts": ROWS["99"],
    "parked": extra("parked_tail parked_bill parked_count"),
    "finite-counter": ROWS["102"],
    "eight-state": ROWS["100"],
    "repeat": orbit("nec_f_orbit_merges_visited"),
    "mixed": ROWS["104"],
}
CLAIMS = {f"L-{k}": v for k, v in ROWS.items()}
CLAIMS["X:thiele_machine_math_spec:spec:counter-not-heat"] = SPEC["calibrated"]
CLAIMS.update({f"X:thiele_machine_math_spec:spec:{k}": v for k, v in SPEC.items()})


def compile_sources(room):
    (room / "Kernel").mkdir()
    for file, source in SOURCES.items():
        (room / file).write_bytes((ROOT / source).read_bytes())
        subprocess.run(["coqc", "-q", *LOAD, file], cwd=room,
                       check=True, stdout=subprocess.DEVNULL)


def reports(room):
    modules = [file[:-2].replace("/", ".") for file in SOURCES]
    names = sorted(set.union(*CLAIMS.values()))
    (room / "Reports.v").write_text(
        "Require " + " ".join(modules) + ".\n"
        + "".join(f"Print Assumptions {name}.\n" for name in names))
    result = subprocess.run(["coqc", "-q", *LOAD, "Reports.v"], cwd=room, text=True,
                            check=True, stdout=subprocess.PIPE)
    if result.stdout.splitlines() != ["Closed under the global context"] * len(names):
        raise ValueError("Unverified history result\n" + result.stdout)
    subprocess.run(["coqchk", "-silent", *LOAD, *modules], cwd=room, check=True)
    for script in EXAMPLES:
        out = subprocess.run([sys.executable, str(ROOT / script)], cwd=room,
                             text=True, check=True, stdout=subprocess.PIPE)
        expected = "failures: 0 []" if script.endswith("ch21_keeping.py") else "failures: 0"
        if [line for line in out.stdout.splitlines() if line.startswith("failures:")] != [expected]:
            raise ValueError(f"Example failure or absent summary in {script}")
    return [key for key, required in CLAIMS.items() if required and required.issubset(names)]


def replay():
    with tempfile.TemporaryDirectory(prefix="peeling-") as tmp:
        room = Path(tmp)
        compile_sources(room)
        return reports(room)


if __name__ == "__main__":
    print(*replay(), sep="\n")
