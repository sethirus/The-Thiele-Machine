"""Rebuild the strip, register, graph and arithmetic results and recheck their dependencies."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
if __name__ == "__main__":
    sys.path.insert(0, str(ROOT))
from scripts.check_ch22_layers import verify_extracted

SOURCES = {"UniversalCertificationCost.v": "coq/kernel/nfi/UniversalCertificationCost.v"}
SOURCES.update({name + ".v": f"monograph/checks/{name}.v" for name in (
    "ch22_toll", "ch22_mixexact", "ch22_xor", "ch22_transform", "ch22_rounding",
    "ch22_threshold_clock", "ch22_tree_clock_growth", "ch22_tree_walk", "ch22_tree_floors")})
for module in ("FreeWalk", "NamedRows", "ClockComparison", "Butterfly", "StripChecks", "WordChecks", "BoardChecks", "DeadlineChecks", "GraphBudget", "Gap", "Orders"):
    SOURCES[module + ".v"] = f"research/frame/{module}.v"
SOURCES["pace_groups.v"] = "monograph/checks/certificates/pace_groups.v"
EXAMPLES = [f"monograph/checks/ch22_{name}.py" for name in (
    "toll", "mixexact", "mixmarks", "mixclock", "xor", "wide", "mixwall")]


def names(module, declarations):
    return {module + "." + name for name in declarations.split()}


WALK = names("ch22_tree_walk.TreeWalk",
             "clock_is_page_sum clean_walk_ok tree_walk_legal_and_clean "
             "tree_walk_never_over_room tree_walk_length subtree_walk jumps_is_least")
ROWS = {
    "T7": names("ch22_toll", "linear_time_law linear_time_ceiling_closed_form "
                "linear_time_schedule linear_time_schedule_one_pebble "
                "one_pebble_linear_time_spends_no_merge") |
        names("Gap", "forced stop piece pieces gap mark_count three") |
        names("StripChecks", "at_pace pace_budget"),
    "T17": names("ch22_toll", "a_comparator_merges_two a_step_beside_idle_registers "
                 "a_comparator_on_a_row_merges_two a_chain_of_halvings "
                 "a_sorter_pays_for_every_order sorting_takes_the_halvings_of_the_orders "
                 "a_sorting_network_has_the_halvings") |
        names("Orders", "counts floors least eight"),
    "T2": names("ch22_toll",
              "ladder_reaches_the_tower space_merge_lower_bound space_merge_law "
              "one_pebble_reaches_one_square") |
        names("StripChecks",
              "three_gaps"),
    "T3": names("ch22_toll",
              "StripMeter.strip_price space_merge_law space_merge_lower_bound space_merge_upper_bound "
              "merge_rounds_move_the_anchor one_pebble_reaches_one_square "
              "space_merge_law_two_pebbles space_merge_law_three_pebbles "
              "space_merge_law_four_pebbles"),
    "T4": names("ch22_toll",
              "merges_needed space_merge_upper_bound space_merge_wall_within_budget "
              "the_price_list_is_as_long_as_the_wall the_fewest_ticks_are_the_cheapest_prices"),
    "T5": names("ch22_toll",
              "free_reach_covers a_free_pebble_pins_nothing a_removal_moves_the_wall_one_step "
              "a_move_moves_the_wall_by_its_toll wall_ge_free_reach wall_covers wall_place "
              "wall_unplace wall_merge the_free_reach_is_exact"),
    "T13": names("ch22_toll",
              "free_moves_keep_the_pinned_pebbles every_board_walks_to_its_pinned_pebbles "
              "the_free_reach_is_exact the_pinned_pebbles_name_the_class "
              "boards_reached_for_free_have_no_pinned_pebble"),
    "T28": names("ch22_xor",
              "two_registers_and_one_mark_reach_five the_register_holds_two_answers_mixed "
              "every_other_move_undoes_itself the_erasure_lands_two_on_one") |
        names("ch22_toll",
              "space_merge_law_two_pebbles") |
        names("ch22_mixexact",
              "the_plain_machine_reaches_the_mixing_wall the_mixing_wall_is_reached "
              "ten_moves_reach_the_wall_with_two_registers") | {"WordChecks.concrete_wall"},
    "T29": names("ch22_mixexact",
              "with_nothing_erased_the_wall_is_bennetts one_register_holds_only_the_first_answer "
              "machine_wall_without_an_erasure mixing_wall_without_a_mark") |
        names("ch22_mixexact.TableCoordinates",
              "rebuild_span projection_one_to_one every_whole_on_table_is_a_penny") |
        names("ch22_mixexact.TurnCoordinates",
              "turned_tags turn_preserves_cleared_span") |
        names("ch22_mixexact.TableReplay",
              "omit_joins any_ghost_leave") |
        names("ch22_mixexact.PivotPath",
              "exchange_reaches_turn eliminate_leave") |
        names("ch22_mixexact.QueryTables",
              "mixing_boards_have_pennies machine_board_reconstruction tables_for_machine_runs") |
        {"BoardChecks.reconstruction"},
    "T32": names("ch22_mixexact",
              "a_cruder_ceiling_for_every_number_of_registers a_cruder_ceiling_for_the_game") |
        {"BoardChecks.ceiling"},
    "T33": names("ch22_mixexact",
              "the_mixing_wall_is_exact the_mixing_wall_is_exact_for_the_plain_machine "
              "the_mixing_game_wall_is_exact the_marks_a_chain_costs "
              "the_marks_an_answer_costs_in_the_game the_plain_machine_reaches_the_mixing_wall "
              "no_register_holds_an_answer_past_the_mixing_wall machine_wall_with_erasures "
              "no_whole_answer_past_the_mixing_wall mixing_wall_with_marks "
              "marks_needed_to_hold_an_answer an_anchored_board_comes_from_an_anchored_board "
              "a_lone_pin_moves_one_step a_query_keeps_the_frozen_part "
              "whole_answers_are_inside_the_reach machine_wall_with_at_most_M_erasures "
              "mixing_wall_with_at_most_M_marks answers_up_to_the_first_wall_cost_no_erasure "
              "wall_zero wall_marks") | {"WordChecks.concrete_wall"},
    "T6": names("ch22_toll",
              "time_lower_bound time_bound_places_and_removals play_frontier_identity mstep_frontier") |
        names("StripChecks",
              "at_pace"),
    "T8": names("ch22_toll",
              "linear_time_ceiling linear_time_ceiling_closed_form "
              "the_cheap_prices_are_the_wall_at_pace_two linear_time_schedule_one_pebble") |
        names("StripChecks",
              "straight cheap_prefix pace_budget"),
    "T9": names("ch22_toll",
              "time_space_merge_law one_pebble_alone_costs_the_recipe "
              "holding_a_square_costs_the_recipe the_recipe_can_be_played "
              "the_hold_recipe_can_be_played the_merge_recipe_can_be_played "
              "the_toll_recipe_can_be_played knill_recursion hcost_zero_hold "
              "the_fewest_ticks_are_the_cheapest_prices the_price_list_is_as_long_as_the_wall"),
    "T10": names("ch22_toll",
              "a_path_plays_the_strip a_path_inherits_the_merge_wall a_path_inherits_the_time_floor "
              "a_path_inherits_the_wall a_path_inherits_the_three_pebble_wall "
              "a_path_inherits_the_time_law gmstep_projects linear_time_ceiling"),
    "T12": names("ch22_toll.EightPointGraph",
              "three_pennies_reach_no_output four_pennies_reach_each_output "
              "nine_pennies_cannot_hold_all_outputs ten_pennies_hold_all_outputs") |
        names("ch22_toll.PrimeButterflies",
              "twelve_butterflies_on_eight_registers"),
    "T16": names("ch22_toll",
              "a_wraparound_butterfly_merges") |
        names("ch22_transform",
              "a_wraparound_butterfly_sends_two_pairs_to_one "
              "the_wraparound_transform_sends_this_many_inputs_to_one"),
    "T23": names("ch22_rounding",
              "a_rounded_butterfly_sends_at_most_two_pairs_to_one "
              "two_pairs_meet_only_when_the_sum_is_odd half_the_pairs_have_an_even_sum "
              "fewer_than_half_the_pairs_have_a_partner a_far_smaller_number_is_forgotten_whole "
              "all_the_smaller_numbers_go_to_one a_step_that_adds_a_rounded_amount_forgets_nothing "
              "fl_rounds_to_the_nearest_with_ties_to_even "
              "a_step_that_adds_an_amount_forgets_nothing_wherever_adding_can_be_undone"),
    "T15": names("DeadlineChecks", "six_deadlines two_per_link") | names(
            "ch22_toll",
            "the_fewest_ticks_to_the_wall "
            "bennetts_count_is_the_fewest_up_to_three_pennies_and_not_from_four_on "
            "the_last_square_costs six_pennies_to_square_sixty a_million_links_in_ten_registers"),
    "T19": names("ch22_toll",
              "any_graph_takes_two_ticks_a_node at_the_fastest_pace_every_node_is_placed_once "
              "more_marks_never_hurt more_pennies_never_hurt gvisits_needs gvisits_placed") |
        {"ch22_toll.FastConstruction.fastest", "GraphBudget.live_budget"},
    "T20": {"ch22_toll.a_tree_takes_two_more_than_its_height",
            "ch22_toll.BoardFolding.a_tree_play_folds_onto_the_triangle",
            "GraphBudget.restrict_square"} |
        names("ch22_toll.PyramidRoom",
              "the_triangle_takes_two_more_than_its_height the_square_takes_one_more_than_its_side") |
        names("ch22_toll.FastConstruction",
              "a_tree_meets_the_floor a_triangle_meets_the_floor a_square_meets_the_floor"),
    "T25": names("ch22_toll",
              "the_clean_tree_bound_through_133 size_exponent_comparison "
              "a_tree_in_its_threshold_room_takes_at_most_its_size_squared") |
        names("GraphBudget", "clock_bridge root_in_quadratic_time through_133") | WALK,
    "T25b": WALK | {"GraphBudget.clock_bridge"} |
        names("ch22_threshold_clock.ThresholdClock", "counted_copies threshold_clock_sandwich") |
        names("ch22_tree_clock_growth.TreeClockGrowth",
              "clock_through_sixteen foot_changes_below_134 clock_below_329_through_133 "
              "clock_jumps_at_134 clock_sandwich clock_between_powers clock_ratio_unbounded "
              "clock_exponent_above clock_exponent_below"),
    "T34": names("ch22_tree_floors",
              "root_touch_and_time reach_floor clean_floor tree_reach_floor tree_clean_floor tree_reach_two_four_is_ten "
              "tree_clean_one_three_is_five tree_clean_two_five_is_seventeen"),
}
TREE_WALL = names("ch22_toll",
    "a_tree_at_the_fastest_pace_has_its_wall a_tree_placed_once_has_its_wall "
    "the_fastest_pace_with_no_marks_needs_this_much_room")
ROWS["T22"] = {
    "ch22_toll.CountedPlays.height_five_counts_are_attained",
    "ch22_toll.CountedPlays.triangle_five_counts_are_attained",
    "ch22_toll.TriangleFive.triangle_five_needs_a_mark",
    "ch22_toll.TriangleFive.tree_five_needs_a_mark",
    "ch22_toll.TriangleClock.triangle_five_weighted_clock",
    "ch22_toll.FiveTickFloor.triangle_five_tick_floor",
    "ch22_toll.FiveTickFloor.tree_five_tick_floor",
    "ch22_toll.TreeSymmetry.tree_swap_preserves_play",
    "ch22_toll.TreeLayers.height_five_lower",
    "ch22_toll.TreeLayers.pace_five_needs_thirteen",
    "ch22_toll.PaceWitness.attained_at_5",
}
ROWS["T27"] = TREE_WALL | {
    "ch22_toll.SmallTreeBudgets.fastest_no_mark_room_two_and_four",
    "ch22_toll.TreeSymmetry.tree_swap_preserves_play",
    "ch22_toll.GroupFloor.group_bounds", "ch22_toll.GroupFloor.root_price",
    "ch22_toll.GroupCheck.no_fast_play",
} | names("ch22_toll.CountedPlays",
          "height_two_counts_are_attained height_three_counts_are_attained "
          "height_four_counts_are_attained height_five_counts_are_attained") | names(
    "ch22_toll.TreeThreeClock", "five_penny_clean_floor height_three_fastest_room "
    "height_three_fastest_needs_mark") | names(
    "ch22_toll.TreeLayers", "pace_four_needs_five pace_five_needs_thirteen") | names(
    "ch22_toll.PaceWitness", "attained_at_4 attained_at_5 attained_at_6") | names(
    "pace_groups.PaceExclusions", "five_clean_excluded six_clean_excluded six_marks_excluded")
ROWS["T30"] = names("ch22_mixexact.TickCount",
    "first_arrivals_for_two_registers first_arrivals_for_three_registers "
    "first_arrivals_for_four_registers_through_seven") | names(
    "ch22_mixexact.ClockWitness", "attained_four exact_four_through_ten") | names(
    "ch22_mixexact.ClockLayers", "certificate_excludes four_clock_exact") | names(
    "ClockComparison", "compare_prefix two_and_three four") | {
    "ch22_mixexact.WholeClock.plain_tick_floor", "ch22_toll.read_off_the_list",
    "ch22_mixexact.machine_wall_without_an_erasure",
}
FIVE_BRIDGE = names("ch22_mixexact.FiveMixWitness", "reached_29 reached_30 reached_31") | {
    "ch22_mixexact.PairReduction.whole_answer_with_two_bits",
    "ch22_mixexact.ClockWitness.attained_five", "ch22_mixexact.ClockWitness.exact_five_through_fifteen",
    "ch22_toll.five_penny_clock", "ClockComparison.first_split",
}
SPEC = {
    "sorting-floor": names("Orders", "counts floors least"),
    "tree-pace": TREE_WALL | ROWS["T19"],
    "wide": ROWS["T16"] | {"Butterfly.two_sided", "ch22_toll.PrimeButterflies.butterfly_recovers_inputs"} |
            names("ch22_toll", "a_chain_of_halvings a_sorter_pays_for_every_order "
                  "a_comparator_on_a_row_merges_two a_sorting_network_has_the_halvings"),
    "mixing-game": ROWS["T29"] | ROWS["T33"] | {"ch22_mixexact.query_split"},
    "mix-anchored": names("ch22_mixexact", "anchored_peel a_lone_pin_moves_one_step "
                          "an_anchored_board_comes_from_an_anchored_board"),
    "fold": ROWS["T20"],
    "anygraph": ROWS["T19"],
    "pin-basic": names("ch22_toll",
              "free_reach_empty free_reach_pinned pinned_app pinned_in pinned_single_far "
              "wall_ge_base wall_ge_free_reach wall_ge_head"),
    "pin-grow": names("ch22_toll",
              "free_reach_grows"),
    "pin-free": names("ch22_toll",
              "pinned_place pinned_unplace wall_place wall_unplace"),
    "pin-merge": names("ch22_toll",
              "wall_merge a_removal_moves_the_wall_one_step"),
    "cut": names("ch22_toll",
              "mstep_low play_low trace_low mstep_high play_high trace_high play_tight play_undo"),
    "lone": names("ch22_toll",
              "one_pebble_alone_costs_the_recipe the_merge_recipe_can_be_played "
              "the_recipe_can_be_played knill_recursion"),
    "mix-walk": names("ch22_mixexact",
              "fr_nil fr_cons_S pinned_shape canonical_fr length_fr frozen_is_cleared "
              "lmap_ins ldiff_xor freeb_le_reach freeb_reach_succ"),
    "mix-read": names("ch22_mixexact",
              "frozen_is_cleared frozen_not_free untouched_is_free length_fr "
              "free_stays_free free_up free_vector_changes_nothing "
              "one_more_register_lifts_the_reach cut_keeps_frozen peel "
              "touch_lmap_keep span_tl_bit pinned_touches_top") |
        names("BoardChecks", "clear_twice frozen_growth empty_truncation"),
    "mix-whole": names("ch22_mixexact",
              "gate_free whole_answers_are_inside_the_reach"),
    "mix-free": names("ch22_mixexact",
              "a_query_keeps_the_frozen_part"),
    "mix-gap": names("ch22_mixexact",
              "no_gap"),
    "mix-back": names("ch22_mixexact",
              "an_anchored_board_comes_from_an_anchored_board"),
    "mix-lone": names("ch22_mixexact",
              "a_lone_pin_moves_one_step"),
    "wall": ROWS["T3"] | ROWS["T4"],
    "pin-normal": ROWS["T13"],
    "wall-number": ROWS["T5"] | {"StripChecks.lift_middle"},
    "mixing": ROWS["T28"],
    "mixing-play": ROWS["T28"],
    "mixing-wall": ROWS["T29"],
    "mixing-ceiling": ROWS["T32"],
    "mixing-exact": ROWS["T33"],
    "pace": ROWS["T6"] | {"StripChecks.straight"},
    "pacewall": ROWS["T8"],
    "timelaw": ROWS["T9"] | ROWS["T3"],
    "projection": ROWS["T10"],
    "rounding": ROWS["T23"],
    "prices": names("ch22_toll",
              "the_fewest_ticks_are_the_cheapest_prices the_price_list_is_the_lists_sorted_together "
              "the_rule_that_builds_a_price_list one_penny_alone_pays_the_prices "
              "the_prices_leave_one_penny_alone the_price_list_is_as_long_as_the_wall "
              "the_cheap_prices_are_the_wall_at_pace_two the_first_price_lists "
              "a_clean_finish_pays_its_own_prices a_clean_finish_has_its_own_wall "
              "one_pebble_alone_costs_the_recipe the_merge_recipe_can_be_played") | {"StripChecks.marginal_seventh"},
}
SPEC["mix-play"] = names("FreeWalk", """
    carry_query carry toggle ladder accessible free_predecessor reach_tight change_free
    descend descend_tight spare""")
SPEC["mix-normal"] = names("FreeWalk", """
    backwards normal stable blank ceiling attain two_components no_raise frozen_reading""")
SPEC["mixing-book"] = names("NamedRows", """
    prepare advance reverse new_mix finish normalize executable distinct pennies
    whole ceiling project retained meter""") | SPEC["mixing-wall"]
MIX_PARTS = (
    "mixing-game", "mixing-wall", "mixing-ceiling", "mixing-play", "mixing-exact",
    "mix-read", "mix-whole", "mix-free", "mix-gap", "mix-back", "mix-lone", "wall",
)
SPEC["mixing-exact-scope"] = set.union(*(SPEC[key] for key in MIX_PARTS)) | {
    "FreeWalk.one_mark",
} | names("ch22_mixexact", """
    query_split a_swap_is_a_query play_inv inv_zero inv_query inv_mark wall_le
    prun_run run_play with_nothing_erased_the_wall_is_bennetts""")
SPEC["wide-reading"] = SPEC["wide"] | ROWS["T12"] | ROWS["T17"]
CLAIMS = {f"L-{k}": v for k, v in ROWS.items()}
CLAIMS["X:room_time_erasure:thm:floors"] = ROWS["T34"]
CLAIMS.update({f"X:thiele_machine_math_spec:spec:{k}": v for k, v in SPEC.items()})
CLAIMS.update({f"X:room_time_erasure:spec:{k}": SPEC[k] for k in (
    "cut", "lone", "timelaw", "prices")})


def compile_sources(room):
    for file, source in SOURCES.items():
        (room / file).write_bytes((ROOT / source).read_bytes())
        subprocess.run(["coqc", "-q", file], cwd=room,
                       check=True, stdout=subprocess.DEVNULL)


def assumptions(room):
    modules = [file[:-2].replace("/", ".") for file in SOURCES]
    names = sorted(set.union(FIVE_BRIDGE, *CLAIMS.values()))
    (room / "Reports.v").write_text(
        "Require " + " ".join(modules) + ".\n"
        + "".join(f"Print Assumptions {name}.\n" for name in names))
    result = subprocess.run(["coqc", "-q", "Reports.v"], cwd=room, text=True,
                            check=True, stdout=subprocess.PIPE)
    if result.stdout.splitlines() != ["Closed under the global context"] * len(names):
        raise ValueError("Unverified strip result\n" + result.stdout)
    return modules, names


def reports(room):
    modules, names = assumptions(room)
    subprocess.run(["coqchk", "-silent", *modules], cwd=room, check=True)
    for script in EXAMPLES:
        out = subprocess.run([sys.executable, str(ROOT / script)], cwd=room,
                             text=True, check=True, stdout=subprocess.PIPE)
        expected = "failures: 0"
        if [line for line in out.stdout.splitlines() if line.startswith("failures:")] != [expected]:
            raise ValueError(f"Example failure or absent summary in {script}")
    return [key for key, required in CLAIMS.items() if required and required.issubset(names)]


DISTANCES = {
    "four": ["Accepted 4926304 rows. Four registers, answers 11-15: 20 24 28 32 38 ticks."],
    "tree": [f"Accepted {n} rows for tree certificate {mode}." for n, mode in (
        (177633, "7"), (813439, "8"), (2918332, "9"), (4451, "pace4"), (164387, "pace5"))],
}


def distances(room):
    # The same two fresh .vo files feed Print Assumptions and extraction.
    # Never trust an old extracted executable or just its return code.
    for game, expected in DISTANCES.items():
        if verify_extracted(game, room) != expected:
            raise ValueError(f"Missing or changed {game} certificate")


MIX_SEARCH = "monograph/checks/ch22_mixexact_search.cpp"


def check_boards(text):
    lines = text.splitlines()
    if len(lines) != 9 or lines[0] != "S=3 n=18: 279482 boards in 6444 classes":
        raise ValueError("Missing complete three-register search")
    for m, (count, wall, anchor) in enumerate([
            (886, 7, 0), (7372, 11, 8), (26964, 13, 10),
            (73052, 15, 12), (171208, 17, 14)]):
        if lines[m + 1] != (
            f"  {m} marks: {count} boards first reached; farthest whole answer {wall}; "
            f"wall {wall}; farthest anchor {anchor}, allowed {anchor}"
        ):
            raise ValueError(f"Missing or altered layer at {m} marks")
    if (lines[-1] != "failures: 0" or re.findall(r"\d+", lines[-3]) != ["0"] * 6
            or re.findall(r"\d+", lines[-2]) != ["2084", "0", "1416", "0", "576"]):
        raise ValueError("Changed mark, anchor or query checks")


def search(room):
    binary = room / "mix-search"
    subprocess.run(["g++", "-O2", "-std=c++17", str(ROOT / MIX_SEARCH), "-o", str(binary)],
                   check=True, cwd=room)

    def run(*args):
        return subprocess.run([str(binary), *map(str, args)], check=True, cwd=room,
                              text=True, stdout=subprocess.PIPE).stdout

    check_boards(run("play", 3, 18, 4))
    # mt19937_64, seed 1. Only the preceding test exhausts a space.
    for slots, squares, counts in [(4, 44, [1462, 0, 1028, 0, 236]),
                                   (5, 60, [1568, 0, 1045, 0, 83])]:
        lines = run("marks", slots, squares, 40000, 1).splitlines()
        if (len(lines) != 2 or lines[1] != "failures: 0"
                or list(map(int, re.findall(r"\d+", lines[0]))) != counts):
            raise ValueError(f"Changed sample for {slots} registers")


def replay():
    with tempfile.TemporaryDirectory(prefix="strip-") as tmp:
        room = Path(tmp)
        compile_sources(room)
        confirmed = reports(room)
        distances(room)
        search(room)
        return confirmed


if __name__ == "__main__":
    print(*replay(), sep="\n")
