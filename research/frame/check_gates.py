"""Replay the free step, cup, gate and history proofs in a clean directory."""
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
SOURCES = {
    "UniversalCertificationCost": "coq/kernel/nfi/UniversalCertificationCost.v",
    "ch11_free_moves_leave_it": "monograph/checks/ch11_free_moves_leave_it.v",
    "ch14_reset_wire": "monograph/checks/ch14_reset_wire.v",
    "ch14_one_change": "monograph/checks/ch14_one_change.v",
    "ch14_a_cup_says_yes": "monograph/checks/ch14_a_cup_says_yes.v",
    "ch16_the_next_level": "monograph/checks/ch16_the_next_level.v",
    "ch17_cannot_rest_on_itself": "monograph/checks/ch17_cannot_rest_on_itself.v",
    "Gates": "research/frame/Gates.v",
}


def names(module, *lemmas):
    return {f"{module}.{lemma}" for lemma in lemmas}


PAIR = "ch16_the_next_level"
ROWS = {
    "42b": names("ch11_free_moves_leave_it",
        "tolled_iff_never_drops_along_a_path",
        "a_free_move_leaves_it_where_it_was"),
    "48b": names("ch14_reset_wire",
        "with_the_wire_nothing_settles",
        "with_the_wire_cut_it_settles_once"),
    "50a": names("ch14_one_change",
        "one_change_means_yes_stays_yes",
        "with_one_change_settling_on_yes_is_saying_yes_once",
        "with_one_change_the_rest_say_no_at_every_stage",
        "a_list_gives_guesses_with_one_change",
        "guesses_with_one_change_give_a_list",
        "each_member_is_written_down_once",
        "one_change_from_no_to_yes_gives_exactly_the_sets_a_program_can_list",
        "each_guess_reads_finitely_many_entries",
        "each_entry_reads_two_guesses"),
    "50b": names("ch14_a_cup_says_yes",
        "up_means_it_happened",
        "up_is_final",
        "an_up_cup_establishes_it_happened",
        "down_was_down",
        "never_down",
        "first_at_down",
        "a_down_cup_is_the_same_whether_it_never_happens_or_happens_next",
        "no_reading_of_one_cup_establishes_it_didnt_happen"),
    "58a": names(PAIR + ".LevelUp",
        "record_never_goes_down",
        "toll_holds",
        "leC_refl",
        "leC_trans",
        "something_settles",
        "a_settling_run_below_settles_the_pair",
        "the_pair_can_be_settled_to_the_top")
        | names(PAIR + ".Compose",
        "stackG_is_a_machine",
        "a_stack_settles"),
    "58b": names(PAIR + ".LevelUp",
        "stepC",
        "the_point_stays"),
    "58c": names(PAIR + ".LevelUp",
        "the_point_stays"),
    "58d": names(PAIR + ".LevelUp",
        "moves_only_on_a_settled_state",
        "rises_only_on_a_settled_state",
        "above_waits",
        "steps_only_on_a_settled_point")
        | names(PAIR,
        "a_blocked_move_is_charged"),
    "58e": names(PAIR + ".LevelUp",
        "two_tolls",
        "total_split",
        "rise_above_is_paid_above")
        | names(PAIR,
        "premises_met_and_bound_reached")
        | names("Gates",
        "strict_bill"),
    "58f": names(PAIR + ".Tower",
        "tower_record_never_goes_down",
        "tower_toll_holds",
        "leT_refl",
        "leT_trans",
        "tower_point_stays",
        "tower_waits",
        "settled_above_means_settled_below",
        "all_settled_below",
        "each_level_pays_one",
        "tower_cost",
        "tower_can_settle",
        "climb_cost")
        | names(PAIR,
        "tower_bound_reached")
        | names("Gates",
        "tight"),
    "58g": names(PAIR + ".LevelUp",
        "one_more_level_one_more_toll",
        "reading_above_only_goes_up")
        | names(PAIR,
        "three_levels_three_tolls"),
    "58h": names(PAIR + ".LevelUp",
        "a_settled_record_does_not_move",
        "what_was_read_is_what_is_there")
        | names(PAIR,
        "settled_yet_still_rising")
        | names("Gates",
        "fixed",
        "final_read"),
    "62": names("ch17_cannot_rest_on_itself",
        "up_stays_up",
        "it_goes_up_at_most_once",
        "from_a_clean_start_an_up_box_went_up_exactly_once",
        "the_check_behind_it_ran_while_it_was_down",
        "it_cannot_rest_on_itself",
        "it_is_grounded",
        "an_honest_box_cannot_rest_on_itself",
        "this_box_is_up_is_never_what_it_went_up_on",
        "raising_only_on_a_passing_check_is_established",
        "an_honest_box_goes_up_on_a_claim_that_does_not_need_it",
        "a_check_that_reads_the_wrong_thing_lets_it_rest_on_itself")
        | names("Gates",
        "both_ends",
        "grounded"),
    "63a": names(PAIR + ".InsideSpace",
        "unsettled_has_twin",
        "no_certificate")
        | names("Gates",
        "scrap"),
}
# The extension to nature has no mathematical verdict. The row names the
# proved constructions of Chapters 16 and 21 and the separate quotient test.
ROWS["63d"] = set.union(*(ROWS["58" + letter] for letter in "acdfh")) | names(
    PAIR + ".InsideSpace", "line_of_the_ones_below", "settled_is_isolated") | names(
    PAIR, "the_next_level_steps_only_on_a_point")
SPEC = {
    "spec:return-arrows": ROWS["42b"],
    "spec:reset-wire": ROWS["48b"],
    "spec:one-change": ROWS["50a"],
    "remark-after-spec:one-change": ROWS["50a"] | ROWS["50b"],
    "spec:standing": set.union(*(ROWS["58" + letter] for letter in "abcdefg")),
    "spec:frozen-read": ROWS["58h"],
    "spec:grounded": ROWS["62"],
    "spec:scrap": ROWS["63a"],
}
CLAIMS = {f"L-{k}": v for k, v in ROWS.items()}
CLAIMS.update({f"X:thiele_machine_math_spec:{k}": v for k, v in SPEC.items()})


def reports(room):
    wanted = sorted(set.union(*CLAIMS.values()))
    (room / "Reports.v").write_text(
        "Require " + " ".join(SOURCES) + ".\n"
        + "".join(f"Print Assumptions {name}.\n" for name in wanted)
    )
    result = subprocess.run(["coqc", "-q", "Reports.v"], cwd=room, text=True,
                            check=True, stdout=subprocess.PIPE)
    if result.stdout.splitlines() != ["Closed under the global context"] * len(wanted):
        raise ValueError("Missing gate proof or open assumption\n" + result.stdout)
    subprocess.run(["coqchk", "-silent", *SOURCES], cwd=room, check=True)
    return [key for key, proofs in CLAIMS.items() if proofs and proofs.issubset(wanted)]


def replay():
    with tempfile.TemporaryDirectory(prefix="gates-") as tmp:
        room = Path(tmp)
        for name, source in SOURCES.items():
            file = name + ".v"
            (room / file).write_bytes((ROOT / source).read_bytes())
            subprocess.run(["coqc", "-q", file], cwd=room, check=True,
                           stdout=subprocess.DEVNULL)
        return reports(room)


if __name__ == "__main__":
    print(*replay(), sep="\n")
