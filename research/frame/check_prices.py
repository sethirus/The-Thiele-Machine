"""Fresh source replay for the price lists and cups in Chapters 3 to 8, 15 and 19."""
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
BASE = ("UniversalCertificationCost", "CommitmentVsErasure", "PermanentCertification",
        "PermanentRecordPricing")
CORE = ("AxCore", "AxMerge", "AxThiele", "StructuralCore", "StructuralCoreCover",
        "StructuralCoreAnyBase", "StructuralRecordAxis", "GrowingRecordCore",
        "GrowingRecord", "AxLatch", "AxLatch2")
SOURCES = {f"Kernel/{m}.v": f"coq/kernel/{d}/{m}.v"
           for d, modules in (("nfi", BASE), ("foundation", CORE)) for m in modules}
SOURCES["Minimal/HeatOrRoom.v"] = "minimal/HeatOrRoom.v"
SOURCES["Minimal/StepLaw.v"] = "minimal/StepLaw.v"
SOURCES["Stopping.v"] = "research/frame/Stopping.v"
SOURCES.update({name + ".v": f"monograph/checks/{name}.v" for name in (
    "ch01_whole_state_and_rule", "ch03_same_list", "ch05_without_the_third_rule", "ch05_how_many_cups",
    "ch09_lines_and_dimension")})
SOURCES["Prices.v"] = "research/frame/Prices.v"
SOURCES.update({
    "Kernel/ShadowPricing.v": "coq/kernel/nfi/ShadowPricing.v",
    "Kernel/AxWindow.v": "coq/kernel/foundation/AxWindow.v",
    "Minimal/CompleteHost.v": "minimal/CompleteHost.v",
    "Minimal/SynchronizedCapacity.v": "minimal/SynchronizedCapacity.v",
    "Landing.v": "research/frame/Landing.v",
})
SOURCES.update({name + ".v": f"monograph/checks/{name}.v" for name in (
    "ch06_a_second_look", "ch06_merged_or_moved", "ch07_every_check_so_far")})
SOURCES["Kernel/NecFThreeState.v"] = "coq/kernel/foundation/NecFThreeState.v"
SOURCES["Kernel/PointerObservable.v"] = "coq/kernel/frontier/PointerObservable.v"
SOURCES["Passing.v"] = "research/frame/Passing.v"
SOURCES["SixPrices.v"] = "research/frame/SixPrices.v"
LOAD = ["-Q", "Kernel", "Kernel", "-Q", "Minimal", "Minimal"]
EXAMPLES = tuple(f"monograph/checks/{name}.py" for name in (
    "ch01_04", "ch05_more_settled", "ch06_looking", "ch07_window", "ch19_worth_keeping"))


def names(module, *items):
    return {module + "." + item for item in items}


def prices(*items):
    return names("Prices", *items)


def landing(*items):
    return names("Landing", *items)


def window(*items):
    return names("Kernel.AxWindow", *items)


LINES = names("ch09_lines_and_dimension", "the_lines_give_back_how_places_compare",
              "with_no_two_level_places_the_lines_give_back_the_places",
              "two_level_places_cross_every_line_together")
DIAGRAM = names("Kernel.NecFThreeState", "nec_f_three_both_merge", "nec_f_three_automorphism_id",
                "nec_f_three_total_app") | names("SixPrices", "endpoints", "requirements", "all_cards")
TWO_PRICES = DIAGRAM | names("SixPrices", "two_choices") | names("Kernel.NecFThreeState",
    "nec_f_three_toll_meets", "nec_f_three_merge_meets", "nec_f_three_bills_differ")
CEILING = names("SixPrices", "only_zero") | names("Kernel.NecFThreeState",
    "nec_f_record_ceiling_unique", "nec_f_three_ceiling_picks_toll")
POINTER = names("Passing", "agreement", "instantiated", "incomparable") | names(
    "Kernel.PointerObservable", "pointer_on_unique")
ROWS = {
    "70": POINTER,
    "72": TWO_PRICES | CEILING,
    "3c": names("ch01_whole_state_and_rule", "any_whole_state_and_rule_has_page_ones_shape",
                "registers_add_two_and_three", "lambda_takes_a_step", "lambda_at_rest_stays"),
    "13": prices("chairs", "cards") | names("Kernel.PermanentRecordPricing", "flip_merges_or_revokes"),
    "14": prices("minimum", "merged") | names("Kernel.PermanentRecordPricing", "forced_priced_iff_merges"),
    "14b": names("ch03_same_list", "toll_list_is_the_cheapest", "bennett_list_is_the_cheapest",
                 "room_list_is_the_least_room", "three_lists_agree", "lists_agree_only_on_that_kind",
                 "room_factor_is_the_biggest_pile"),
    "15": prices("strip", "stamp") | names("Kernel.PermanentCertification",
          "revocable_certificate_escapes", "free_merge_escapes", "unbounded_history_escapes"),
    "16": prices("worst", "two_three", "spread", "squeeze") | names("Kernel.PermanentRecordPricing",
          "permanent_flips_compression_bound", "quad_stamp_cost_two_is_priced", "quad_stamp_needs_two"),
    "19": prices("old_yes"),
    "20": prices("smallest", "stamp", "two_boxes", "no_toggle") | names("Kernel.AxThiele", "latch_is_thiele", "latch_merges",
          "no_one_state_member", "two_state_member_has_latch_move", "toggle_is_not_thiele"),
    "20b": prices("any_question"),
    "20c": prices("free", "fixed"),
    "21": prices("minimum", "unique", "counted", "once") | names("Kernel.AxCore", "ax_cost_ge_exits"),
    "23": LINES | prices("kept", "threshold_row") | names("Kernel.AxLatch2", "chain_bits_exact",
          "chain_vec_nth", "chain_vec_le", "chain_vec_inj"),
    "23b": names("ch05_without_the_third_rule", "level_places_leave_the_same_cups_up",
           "a_step_between_level_places_turns_up_no_cup", "side_le_refl", "side_le_trans",
           "left_and_right_sit_level", "the_swap_moves_on_every_step", "no_cup_ever_moves",
           "the_toll_asks_nothing_of_the_swap", "the_swap_never_settles_anything"),
    "24": prices("each", "cups", "counted", "changed") | names("Kernel.AxLatch", "ax_a2_iff_views"),
    "24b": prices("three") | names("Kernel.AxLatch", "chain3_not_join_latch")
            | names("Kernel.GrowingRecord", "one_latch_refuted"),
    "24c": LINES | names("ch05_how_many_cups", "a_climb_needs_a_cup_for_every_step",
           "telling_places_apart_needs_enough_cups", "the_fan_is_a_dimension",
           "one_cup_cant_tell_the_fan_apart", "two_cups_tell_the_fan_apart",
           "two_cups_cant_show_the_fan", "three_cups_show_the_fan", "the_crown_is_a_dimension",
           "two_cups_cant_tell_the_crown_apart", "three_cups_tell_the_crown_apart",
           "three_cups_cant_show_the_crown", "four_cups_show_the_crown"),
    "25": landing("undo", "demon") | names("ch06_a_second_look",
          "a_second_look_hands_the_page_back", "one_look_shows_a_second_blanks"),
    "26": landing("rows", "eight_to_one"),
    "26b": landing("tiny", "ring", "reversible"),
    "26c": names("Minimal.SynchronizedCapacity", "spacetime_embedding_injective",
           "synchronized_population_distinct", "synchronized_population_count",
           "synchronized_capacity_bound"),
    "27a": names("ch06_merged_or_moved", "pairs_fit_in_the_grid",
           "lost_at_most_merged_plus_moved", "a_run_can_split_the_bill"),
    "27b": landing("reader", "actual"),
    "28": landing("floor_high", "safe_low", "over", "exact_price", "same_prices", "tight")
          | window("ax_window_collision_overcharges", "ax_window_no_exact_price",
                   "ax_window_sees_record_exact", "ax_overcharge_lower", "ax_overcharge_tight"),
    "28a": names("ch07_every_check_so_far", "the_bit_says_whether_every_check_so_far_passed",
           "the_bit_is_the_and_of_the_checks_so_far", "one_failure_turns_it_down_for_good",
           "down_stays_down", "the_stamp_says_whether_some_check_passed", "the_stamp_stays_up",
           "they_answer_different_questions"),
    "28b": landing("conflict", "same_extra", "four"),
    "30": landing("flag", "second_hidden"),
    "33b": LINES,
    "51": landing("inside", "finite_chairs", "crush", "across"),
    "51b": prices("worst", "spread") | landing("eight_to_one", "inside"),
    "52": window("ax_exact_without_position", "ax_exact_under_observed_raise_decision"),
    "52b": window("ax_exact_under_observed_raise_decision", "ax_window_exact_iff_no_collision"),
}
SPEC = {
    "pointer-def": POINTER, "pointer-unique": POINTER,
    "carriers": names("Passing", "local_view", "assemble", "two_slips"),
    "three-states": DIAGRAM, "list-no-choice": TWO_PRICES, "ceiling-chooses": CEILING,
    "demon": ROWS["25"], "row-shrinks": ROWS["26"], "watcher-not-bound": ROWS["25"],
    "ring": ROWS["26b"], "finish-together": ROWS["26c"],
    "reader": ROWS["27b"], "four-readers": landing("four"),
    "album": landing("same_album", "hidden", "tiles"), "transcript": ROWS["28b"],
    "show-move": landing("CounterViews.first_cup", "CounterViews.parity_prices",
                         "CounterViews.no_fixed_price", "CounterViews.count_hidden", "exact_price"),
    "clash-row": landing("exact_price", "over") | window("ax_window_no_exact_price"),
    "and-bit": ROWS["28a"], "clerk-def": ROWS["28"], "clerk": ROWS["28"],
    "two-computers": ROWS["30"], "finite-chairs": landing("finite_chairs"),
    "crush-pile": ROWS["51"], "halving-piles": ROWS["51b"],
    "bennett": ROWS["14"], "merge-or-revoke": ROWS["13"], "three-cards": prices("cards"),
    "forced": ROWS["14"], "forced-kept": prices("chairs", "merged"),
    "three-doors": ROWS["15"], "halving": prices("worst"),
    "worst-pile": prices("worst", "two_three"), "squeeze": ROWS["16"],
    "run-count": prices("at_most", "telescope", "drop"),
    "latch": ROWS["20"], "smallest": ROWS["20"] | prices("counted", "once"),
    "coin-lift": prices("coin", "shadow", "one_place"),
    "which-question": ROWS["20b"] | ROWS["20c"], "cheapest": ROWS["21"],
    "cup-latch": prices("kept"), "row-cups": ROWS["23"], "antisym": ROWS["23b"] | LINES,
    "turns-up": prices("cups"), "toll-cups": ROWS["24"], "one-cup": ROWS["24b"],
    "how-many-cups": ROWS["24c"], "toll-direction": prices("chairs", "kept", "direction"),
}
REMARKS = {
    "show-move": ROWS["28"],
    "transcript": ROWS["28b"],
    "coin-lift": prices("working_witness") | names("Stopping", "membership", "toll_member", "stays"),
    "cheapest": prices("minimum", "stamp") | names("Kernel.AxThiele", "latch_is_thiele"),
    "toll-direction": prices("every_height") | ROWS["15"],
}
CLAIMS = {f"L-{key}": v for key, v in ROWS.items()}
CLAIMS.update({f"X:thiele_machine_math_spec:spec:{k}": v for k, v in SPEC.items()})
CLAIMS.update({f"X:thiele_machine_math_spec:remark-after-spec:{k}": v for k, v in REMARKS.items()})


def reports(directory):
    modules = [file[:-2].replace("/", ".") for file in SOURCES]
    wanted = sorted(set.union(*CLAIMS.values()))
    (directory / "Reports.v").write_text("Require " + " ".join(modules) + ".\n" +
        "".join(f"Print Assumptions {proof}.\n" for proof in wanted))
    result = subprocess.run(["coqc", "-q", *LOAD, "Reports.v"], cwd=directory,
                            check=True, text=True, stdout=subprocess.PIPE)
    if result.stdout.splitlines() != ["Closed under the global context"] * len(wanted):
        raise ValueError("Incomplete price proofs or open assumptions\n" + result.stdout)
    subprocess.run(["coqchk", "-silent", *LOAD, *modules], cwd=directory, check=True)
    for script in EXAMPLES:
        examples = subprocess.run([sys.executable, str(ROOT / script)], cwd=directory,
                                  check=True, text=True, stdout=subprocess.PIPE)
        if script.endswith("ch19_worth_keeping.py"):
            if examples.stdout.splitlines() != ["prices meeting the naming-free list: 3", "failures: 0 []"]:
                raise ValueError("Missing or failed Chapter 19 examples")
            continue
        if [s for s in examples.stdout.splitlines() if s.startswith("failures:")] != ["failures: 0"]:
            raise ValueError(f"Missing or failed examples for {script}")
    return [key for key, needed in CLAIMS.items() if needed and needed.issubset(wanted)]


def replay():
    with tempfile.TemporaryDirectory(prefix="prices-") as tmp:
        room = Path(tmp)
        for folder in ("Kernel", "Minimal"):
            (room / folder).mkdir()
        for file, source in SOURCES.items():
            (room / file).write_bytes((ROOT / source).read_bytes())
            subprocess.run(["coqc", "-q", *LOAD, file], cwd=room, check=True,
                           stdout=subprocess.DEVNULL)
        return reports(room)


if __name__ == "__main__":
    print(*replay(), sep="\n")
