"""One fresh replay for partitions, counters and finite tests."""
from pathlib import Path
import subprocess
import tempfile
import sys

ROOT = Path(__file__).resolve().parents[2]
LOAD = ["-Q", "Kernel", "Kernel", "-Q", "Minimal", "Minimal"]
SOURCES = {f"Kernel/{name}.v": f"coq/kernel/{folder}/{name}.v" for folder, files in (
    ("nfi", ("UniversalCertificationCost", "CommitmentVsErasure", "PermanentCertification",
             "CostSemanticsComparison", "CostFrameworks", "DecisionTreeBound")),
    ("foundation", ("NecFFloor", "NecFCounter", "NecFPaperToys")),
) for name in files}
SOURCES.update({f"Minimal/{name}.v": f"minimal/{name}.v"
                for name in ("NecTPartition", "Grouping")})
SOURCES.update({f"{name}.v": f"monograph/checks/{name}.v" for name in (
    "ch03_price_on_the_move", "ch10_walking_arrow", "ch11_one_price_per_button",
    "ch12_count_the_rivals")})


def compile_sources(room):
    for folder in ("Kernel", "Minimal"):
        (room / folder).mkdir()
    for file, source in SOURCES.items():
        (room / file).write_bytes((ROOT / source).read_bytes())
        subprocess.run(["coqc", "-q", *LOAD, file], cwd=room,
                       check=True, stdout=subprocess.DEVNULL)


SOURCES.update({name + ".v": f"research/frame/{name}.v" for name in
                ("CountRuns", "CountQuestions", "CheckedWrites", "Descriptions")})
EXAMPLES = [f"monograph/checks/{name}.py" for name in (
    "ch09_settled", "ch10_structure", "ch11_counter", "ch12_lean_on", "ch13_insight")]


def proofs(module, names):
    return {module + "." + name for name in names.split()}


def runs(names):
    return proofs("CountRuns", names)


def questions(names):
    return proofs("CountQuestions", names)


def counter(names):
    return proofs("Kernel.NecFCounter", " ".join("nec_f_" + n for n in names.split()))


def tests(names):
    return proofs("ch12_count_the_rivals", names)


def desk(names):
    return proofs("CheckedWrites", names)


BLOCKS = proofs("Minimal.NecTPartition", """
    nec_t_rel_of_partition_equiv nec_t_blocks_of_equiv_partition nec_t_rel_round_trip
    nec_t_blocks_round_trip""")
CUPS = desk("machine marked established collision copy later")
WALK = proofs("ch10_walking_arrow", "walking_arrow_is_one_way_split plain_dots_is_closed_split")
PAY = proofs("ch11_one_price_per_button", """
    the_floor_is_the_toll the_two_leave_one_price
    one_price_per_button_meets_both_only_where_nothing_goes_up no_price_per_button_meets_both
    the_latch_meets_both_by_where_it_starts the_latch_has_no_exact_price_per_button""")
SHARE = tests("""a_set_share_bounds_the_halvings the_survivors_are_on_the_list_and_keep_the_start
    the_run_narrows_its_list_and_pays test_steps_le_paid_steps paid_steps_le_paid""") | questions("share")
LEAVES = tests("""leaves_le_two_to_the_depth halvings_point_at_one
    a_covered_narrowing_is_paid_for""") | questions("capacity")
BOARD = proofs("Kernel.NecFPaperToys", "nec_f_board_floor_flat nec_f_board_no_wait") | runs("board")
ROWS = {
    "33": BLOCKS | WALK | CUPS | questions("parts") | desk("wrong door"),
    "35": BLOCKS | questions("pullback") | proofs("ch10_walking_arrow", """
        same_is_a_sameness order_respects_buckets doors_go_one_way"""),
    "36": WALK | questions("minimum smallest available direction arrow_min"),
    "39": counter("""conservation initiality counter_monotone conservation_iff_rule
        initiality_reachable_rule initiality_iff initiality_needs_zero_start
        initiality_needs_reachable"""),
    "40": counter("finite_counter_charges_nothing") | runs("endless cycle_free new_landing"),
    "41": PAY | proofs("Kernel.CostFrameworks", "a2_and_aara_iff_exact") | runs("count paid"),
    "41b": proofs("ch03_price_on_the_move", """button_floor_and_capable_ceiling_leave_cstar
        p_ex_on_move_name_is_cstar cstar_overcharge_exact one_move_is_a_clock""") | runs("capable"),
    "43": proofs("Minimal.Grouping", """grouping_sound_structural sound_transfers_iff_refines
        sound_only_for_refinements""") | questions("transfer depends lose"),
    "44": LEAVES | SHARE | questions("eight two_enough")
        | proofs("Kernel.DecisionTreeBound", """decision_tree_leaves_le_pow2_depth
            decision_tree_log2_up_leaf_bound""")
        | tests("eight_things_and_one_question the_share_does_real_work"),
    "46": BOARD | runs("paid uncharged"),
    "47": BOARD | runs("checked"),
}
SPEC = {
    "sorter-copier": CUPS, "established-scope": CUPS | desk("wrong"),
    "settled-def": questions("parts") | desk("door"),
    "settled": ROWS["33"], "ballots": questions("ballots"),
    "halmos": BLOCKS, "order-doors": ROWS["35"],
    "ruler": questions("minimum smallest available"),
    "one-question": questions("minimum smallest available"),
    "question-split": questions("orientations two_blocks parts"),
    "walking-arrow": WALK | questions("direction arrow_min"),
    "mdl": proofs("Descriptions", "patterns"),
    "few-short": proofs("Descriptions", "all_words short_words size few"),
    "buckets": questions("buckets"),
    "counter-def": ROWS["39"], "conservation": ROWS["39"], "one-count": ROWS["39"],
    "counter-fresh": ROWS["40"], "counter-scope": ROWS["39"],
    "switch-history": runs("switch"),
    "potential": runs("potential_floor potential_ceiling"),
    "stack": runs("stack"), "floor-ceiling": ROWS["41"], "count-window": runs("blind"),
    "not-proves-true": CUPS | desk("wrong"), "narrower-test": questions("narrower"),
    "cards-test": desk("cards"), "question-tree": LEAVES, "share": SHARE,
    "share-needed": tests("eight_things_and_one_question the_share_does_real_work"),
    "clock": runs("clock_pays repeat_cost") | PAY,
    "two-climb": runs("two_climbs"),
    "grouping": ROWS["43"], "insight": ROWS["46"], "price-flat": ROWS["46"],
    "no-wait": ROWS["47"],
}
REMARKS = {
    "grouping": questions("old_key transfer lose"),
    "settled": CUPS | desk("wrong"),
    "buckets": questions("identity buckets"),
    "no-wait": runs("checked") | CUPS,
}
CLAIMS = {f"L-{k}": v for k, v in ROWS.items()}
CLAIMS.update({f"X:thiele_machine_math_spec:spec:{k}": v for k, v in SPEC.items()})
CLAIMS.update({f"X:thiele_machine_math_spec:remark-after-spec:{k}": v for k, v in REMARKS.items()})


def reports(room):
    modules = [file[:-2].replace("/", ".") for file in SOURCES]
    names = sorted(set.union(*CLAIMS.values()))
    (room / "Reports.v").write_text(
        "Require " + " ".join(modules) + ".\n"
        + "".join(f"Print Assumptions {name}.\n" for name in names))
    result = subprocess.run(["coqc", "-q", *LOAD, "Reports.v"], cwd=room, text=True,
                            check=True, stdout=subprocess.PIPE)
    if result.stdout.splitlines() != ["Closed under the global context"] * len(names):
        raise ValueError("Unverified count or grouping result\n" + result.stdout)
    subprocess.run(["coqchk", "-silent", *LOAD, *modules], cwd=room, check=True)
    for script in EXAMPLES:
        out = subprocess.run([sys.executable, str(ROOT / script)], cwd=room,
                             text=True, check=True, stdout=subprocess.PIPE)
        if [line for line in out.stdout.splitlines() if line.startswith("failures:")] != ["failures: 0"]:
            raise ValueError(f"Example failure or absent summary in {script}")
    return [key for key, required in CLAIMS.items() if required and required.issubset(names)]


def replay():
    with tempfile.TemporaryDirectory(prefix="counts-") as tmp:
        room = Path(tmp)
        compile_sources(room)
        return reports(room)


if __name__ == "__main__":
    print(*replay(), sep="\n")
