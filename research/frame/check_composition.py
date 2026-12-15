"""Check the two table conventions, separate records, composition and branching."""
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
KERNEL = ("nfi/UniversalCertificationCost", "nfi/CommitmentVsErasure", "nfi/PermanentCertification",
          "foundation/AxCore", "foundation/AxMerge", "foundation/AxThiele",
          "foundation/ProperSubsumption", "nfi/ShadowLift", "nfi/ShadowTuring",
          "nfi/TuringComplete", "nfi/PreorderShadow", "nfi/PreorderTuring",
          "computability/WLang", "computability/WLib", "computability/WTuring",
          "computability/UInterp", "computability/Universal")
SOURCES = {f"Kernel/{Path(m).name}.v": f"coq/kernel/{m}.v" for m in KERNEL}
SOURCES.update({m + ".v": f"monograph/checks/{m}.v" for m in (
    "ch23_shown", "ch23_wired_together", "ch23_final_answers", "ch23_pair_exact_test",
    "ch23_what_a_run_computes", "ch16_the_next_level")})
SOURCES.update({"NondetChairs.v": "minimal/NondetChairs.v", "VerifierSmall.v": "minimal/VerifierSmall.v",
                "Closing.v": "research/frame/Closing.v", "Direction.v": "research/frame/Direction.v"})
EXAMPLES = [f"monograph/checks/ch23_{m}.py" for m in ("shown", "what_a_run_computes", "record_beside")]
FLAGS = ["-R", "Kernel", "Kernel"]


def names(module, declarations):
    return {module + "." + name for name in declarations.split()}


ROWS = {
    "109": names("ch23_shown",
              "any_mark_can_be_written") |
        names("Closing",
              "single_entry legal_patch other_entries"),
    "110": names("Kernel.AxThiele",
              "moving_machine_is_a_shadow history_lift_shadow latch_is_thiele "
              "notebook_projects_every_run notebook_is_thiele") |
        names("Closing",
              "raises_on_first original_run"),
    "110b": names("Kernel.PreorderShadow",
              "preorder_lift_is_thiele preorder_lift_shadow preorder_base_moves_conservative"),
    "110c": names("Kernel.PreorderShadow",
              "preorder_collision preorder_record_independent preorder_ledger_independent "
              "preorder_no_verifier preorder_no_verifier_for_the_raise "
              "preorder_every_window_printed"),
    "110d": names("Kernel.PreorderShadow",
              "only_simulate_order encoded_member_only_simulated "
              "preorder_lift_survives_added_rules") |
        names("Kernel.PreorderTuring",
              "tm_order_record_lowered tm_order_record_printed"),
    "110e": names("Kernel.ShadowLift",
              "lift_no_verifier") |
        names("VerifierSmall",
              "ver_collision_blocks"),
    "110a": names("ch23_what_a_run_computes",
              "a_run_settles_something_exactly_when_there_is_no_way_back "
              "it_is_a_thiele_machine_exactly_when at_no_price_it_keeps_every_line_but_the_toll") |
        names("Kernel.AxThiele",
              "moving_machine_is_a_shadow") |
        names("Kernel.TuringComplete",
              "tick_lift_is_thiele turing_complete tick_stop_permanent computes_iff_kept "
              "tick_lift_computes_kept") |
        names("Kernel.Universal",
              "universal_thiele_machine") |
        names("Closing",
              "raises_on_first original_run"),
    "111": names("ch23_shown",
              "either_keeps_toll both_keeps_toll both_from_clean_costs_two first_not_second_falls"),
    "111b": names("ch23_pair_exact_test",
              "no_rise_without_a_part_obeys_the_toll the_test_by_move_name "
              "a_rise_with_no_part_rising_can_still_obey"),
    "111c": names("ch23_wired_together",
              "wiring_keeps_what_a_part_owes both_up_never_comes_down the_copy_settles_both_up "
              "the_copy_lands_two_on_one a_copier_alone_settles_nothing "
              "wired_in_the_copy_must_cost"),
    "111d": names("ch16_the_next_level.Compose",
              "stack_is_a_machine joining_order_does_not_matter one_under_changes_nothing "
              "one_on_top_changes_nothing one_beside_changes_nothing "
              "with_the_upper_reading_alone_one_on_top_is_not_nothing the_unit_settles_nothing "
              "standing_on_is_not_symmetric"),
    "111e": names("ch16_the_next_level.Compose",
              "side_by_side_is_a_machine side_by_side_either_way_round "
              "side_by_side_grouping_does_not_matter a_stack_settles side_by_side_settles "
              "side_by_side_settles_right"),
    "111f": names("ch16_the_next_level.Compose",
              "interchange_goes_one_way runs_go_one_way they_agree_once_both_below_say_yes "
              "interchange_is_not_an_equality nothing_above_is_up_until_both_below_are "
              "with_either_it_goes_the_other_way with_either_it_is_not_an_equality_either "
              "with_a_reading_for_each_move_they_are_the_same lower_moves_agree "
              "mu_keeps_the_price the_two_stacks_get_there the_pair_on_the_pair_never_does") |
        {"Closing.either_replay"},
    "112": names("ch23_shown",
              "repeat_after_raise_merges") |
        names("NondetChairs",
              "nondet_merge") |
        names("Closing",
              "branching no_meeting_no_repeat diary_witness"),
    "115": names("ch23_shown",
              "listing_lists_exactly_the_accepted falls_yes_forever_iff_never_stops"),
    "115b": names("ch23_final_answers",
              "final_answers_are_a_reading_that_never_goes_back"),
}
RUN = "ch23_what_a_run_computes"
ROWS["110e"] |= ROWS["109"] | ROWS["110c"] | {"Closing.stop_merge", "Closing.stops_is_thiele"}
ROWS["110a"] |= ROWS["110"]
SPEC = {
    "pair": ROWS["111"],
    "branch-choice": {"Closing.branching"},
    "branch-run": {"ch23_shown.repeat_after_raise_merges", "Closing.no_meeting_no_repeat",
                   "Closing.diary_witness"},
    "turing-marks": {"Closing.single_entry", "Closing.legal_patch"},
    "blind-turing": {"Closing.other_entries", "ch23_shown.any_mark_can_be_written"},
    "blind-stop": {"Closing.stop_merge", "Closing.stops_is_thiele"},
    "final-answers": ROWS["115b"],
    "three-definitions": names(RUN,
              "the_stopping_definition_is_a_box_that_goes_up_and_stays "
              "a_run_that_stops_later_than_it_starts_raised_the_box a_figure_once_printed_is_kept "
              "what_turings_machine_computes_is_boxes_that_stay "
              "the_limit_definition_is_a_box_that_goes_up_and_stays"),
    "computes-pressed": names(RUN,
              "with_every_move_undone_there_is_always_a_way_back "
              "with_every_move_undone_nothing_is_settled "
              "a_machine_that_stops_and_stays_lands_two_on_one "
              "a_run_settles_something_exactly_when_there_is_no_way_back"),
}
# The first-move flag is insufficient for this statement. The box must
# rise exactly on arrival at the selected state, which may take many moves.
SPEC["blindfold"] = names("Kernel.AxThiele",
    "history_lift_is_thiele history_lift_shadow history_lift_bit_up history_lift_bit_stays "
    "shadow_hides_history shadow_hides_history_reachable") | {"Direction.blindfold"}
SPEC["lambda"] = SPEC["branch-run"] | {"Direction.Beta.unused", "Direction.Beta.collision"}
SPEC["listing"] = ROWS["115"] | ROWS["115b"] | names("Direction",
    "Listing.persistent Listing.from_list Listing.no_complement eventual")
SPEC["computes-reading"] = SPEC["three-definitions"] | names(RUN,
    "a_late_look_can_rely_on_it_exactly_when_it_is_kept kept_is_what_every_later_look_agrees_on "
    "with_no_two_arrows_meeting_the_machine_comes_back_to_its_start_again_and_again "
    "DeclaredInterface.timed_gate") | {"Direction.later_disagreement"}
SPEC["computes-pressed-reading"] = SPEC["computes-pressed"] | names(RUN,
    "with_no_two_arrows_meeting_nothing_is_settled DeclaredInterface.timed_gate") | names(
    "Direction", "infinite_counter joint_return")
SPEC["direction"] = SPEC["blindfold"] | names(RUN,
    "a_run_settles_something_exactly_when_there_is_no_way_back "
    "what_is_kept_grows_exactly_where_there_is_no_way_back "
    "with_one_rule_a_run_computes_something_exactly_when_its_start_never_comes_back "
    "any_record_that_stays_rises_only_where_there_is_no_way_back "
    "a_record_that_stays_is_made_of_kept_questions "
    "it_is_a_thiele_machine_exactly_when at_no_price_it_keeps_every_line_but_the_toll "
    "with_no_two_arrows_meeting_nothing_is_settled a_move_with_no_way_back_lands_two_on_one")
CLAIMS = {f"L-{k}": v for k, v in ROWS.items()}
CLAIMS.update({f"X:thiele_machine_math_spec:spec:{k}": v for k, v in SPEC.items()})


def compile_sources(room):
    (room / "Kernel").mkdir()
    for file, source in SOURCES.items():
        (room / file).write_bytes((ROOT / source).read_bytes())
        subprocess.run(["coqc", "-q", *FLAGS, file], cwd=room,
                       check=True, stdout=subprocess.DEVNULL)


def assumptions(room):
    modules = [file[:-2].replace("/", ".") for file in SOURCES]
    names = sorted(set.union(*CLAIMS.values()))
    (room / "Reports.v").write_text(
        "Require " + " ".join(modules) + ".\n"
        + "".join(f"Print Assumptions {name}.\n" for name in names))
    result = subprocess.run(["coqc", "-q", *FLAGS, "Reports.v"], cwd=room, text=True,
                            check=True, stdout=subprocess.PIPE)
    if result.stdout.splitlines() != ["Closed under the global context"] * len(names):
        raise ValueError("Unverified composition result\n" + result.stdout)
    return modules, names


def reports(room):
    modules, names = assumptions(room)
    subprocess.run(["coqchk", "-silent", *FLAGS, *modules], cwd=room, check=True)
    for script in EXAMPLES:
        out = subprocess.run([sys.executable, str(ROOT / script)], cwd=room,
                             text=True, check=True, stdout=subprocess.PIPE)
        expected = "failures: 0 []"
        if [line for line in out.stdout.splitlines() if line.startswith("failures:")] != [expected]:
            raise ValueError(f"Example failure or absent summary in {script}")
    return [key for key, required in CLAIMS.items() if required and required.issubset(names)]


def replay():
    with tempfile.TemporaryDirectory(prefix="composition-") as tmp:
        room = Path(tmp)
        compile_sources(room)
        return reports(room)


if __name__ == "__main__":
    print(*replay(), sep="\n")
