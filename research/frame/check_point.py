"""Replay the opening claims together, in a fresh directory with no saved objects."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
CHECKS = ROOT / "monograph/checks"
MODULES = ("ch00_the_point", "ch00_free_alone", "ch00_free_loopholes",
           "ch00_free_trilemma", "ch00_free_breaker_runs", "PointCheck")
POINT, ALONE, END, ROAD, RUN, EXTRA = MODULES


def names(module, *proofs):
    return {f"{module}.{proof}" for proof in proofs}


LEDGER = {
    1: names(EXTRA, "same_address"),
    2: names(POINT, "zero_dimensions_have_one_place", "the_place_tells_nothing")
       | names(EXTRA, "zero_place"),
    3: names(POINT, "a_point_has_no_room_for_two_parts", "whatever_a_point_is_it_is_one_of_three")
       | names(EXTRA, "ink_is_extra", "one_question"),
    4: names(POINT, "with_its_edge_open_a_point_reads_as_nothing",
             "shut_it_can_be_told_from_nothing", "the_place_tells_nothing"),
    5: names(EXTRA, "weaker_shut") | names(POINT, "going_in_obeys_the_rules"),
    6: names(POINT, "three_ways_to_be", "whatever_a_point_is_it_is_one_of_three")
       | names(EXTRA, "three_reports", "one_question"),
    7: names(POINT, "every_move_inside_a_point_lands_where_it_started")
       | names(EXTRA, "both_moves", "zero_place"),
    8: names(POINT, "the_two_shut_ways_are_mirror_images", "every_run_of_the_point_has_a_mirror_run"),
    9: names(EXTRA, "both_moves"),
    10: names(POINT, "settling_lands_two_arrows_on_one", "however_it_moves_two_arrows_meet",
              "going_in_obeys_the_rules") | names(EXTRA, "both_moves"),
    11: names(ALONE, "alone_and_able_to_lose_it_shuts_for_nothing"),
    12: names(ALONE, "the_forgotten_road_is_kept_outside")
        | names(END, "b1_wherever_it_shuts_the_outside_keeps_the_road"),
    13: names(ALONE, "alone_and_losing_nothing_it_never_shuts"),
    14: names(END, "f2_alone_it_can_shut_for_free_if_the_world_ends",
              "f1_counting_the_end_ending_is_forgetting",
              "f1_shut_and_end_forgets_once_the_end_is_counted"),
    15: names(EXTRA, "counted_stop"),
    16: names(ROAD, "settled_lands_somewhere_new", "point_with_finite_outside_never_shuts")
        | names(RUN, "the_outside_never_repeats_while_shut")
        | names(END, "b2_a_finite_outside_never_lets_it_shut_however_it_picks"),
}
SPEC = {
    "place": LEDGER[1] | LEDGER[2] | LEDGER[3],
    "three": LEDGER[2] | LEDGER[3] | LEDGER[4] | LEDGER[6] | LEDGER[7],
    "machine": LEDGER[5] | LEDGER[9] | LEDGER[10],
    "merge": LEDGER[8] | LEDGER[10] | names(EXTRA, "same_move"),
    "whole": LEDGER[12] | LEDGER[13] | names(END, "law_never_reopens", "iter_shift"),
    "two-worlds": LEDGER[12] | LEDGER[13],
    "end": LEDGER[15],
    "end-merge": LEDGER[14] | LEDGER[15],
    "finite": LEDGER[16],
}
CLAIMS = {f"L-P{k}": v for k, v in LEDGER.items()}
CLAIMS.update({f"X:thiele_machine_math_spec:spec:pt-{k}": v for k, v in SPEC.items()})


def closed_reports(directory):
    required = sorted(set.union(*CLAIMS.values()))
    probe = directory / "Read.v"
    probe.write_text("Require " + " ".join(MODULES) + ".\n" +
                     "".join(f"Print Assumptions {name}.\n" for name in required))
    result = subprocess.run(["coqc", "-q", probe.name], cwd=directory, check=True,
                            text=True, stdout=subprocess.PIPE)
    if result.stdout.splitlines() != ["Closed under the global context"] * len(required):
        raise ValueError("Missing report or open assumption in the point proofs")
    return set(required)


def check_examples(module, report):
    marker = "total failures" if module == END else "failures"
    if re.findall(rf"^{marker}: (.*)$", report, re.M) != ["0"]:
        raise ValueError(f"Missing or failed example report for {module}")


def replay():
    with tempfile.TemporaryDirectory(prefix="opening-") as tmp:
        directory = Path(tmp)
        for module in MODULES:
            folder = Path(__file__).parent if module == EXTRA else CHECKS
            source = folder / (module + ".v")
            (directory / source.name).write_bytes(source.read_bytes())
            subprocess.run(["coqc", "-q", source.name], cwd=tmp, check=True,
                           stdout=subprocess.DEVNULL)
        checked = closed_reports(directory)
        subprocess.run(["coqchk", "-silent", *MODULES], cwd=tmp, check=True)
        for module in MODULES[:4]:
            result = subprocess.run([sys.executable, str(CHECKS / (module + ".py"))],
                                    cwd=tmp, check=True, text=True, stdout=subprocess.PIPE)
            check_examples(module, result.stdout)
    return [key for key, needed in CLAIMS.items() if needed and needed <= checked]


if __name__ == "__main__":
    print(*replay(), sep="\n")
