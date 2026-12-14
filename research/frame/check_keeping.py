"""Chapter zero, including the kernel definition and the arbitrary-set converse."""
from pathlib import Path
import subprocess
import sys
import tempfile

if __package__:
    from . import check_point as first
else:
    import check_point as first

ROOT = first.ROOT
HERE = Path(__file__).resolve().parent
KERNEL = ("UniversalCertificationCost", "CommitmentVsErasure", "PermanentCertification",
          "AxCore", "AxMerge", "AxThiele")
SOURCES = {f"Kernel/{m}.v": f"coq/kernel/{d}/{m}.v"
           for d, modules in (("nfi", KERNEL[:3]), ("foundation", KERNEL[3:]))
           for m in modules}
SOURCES.update({"NoisyChairs.v": "minimal/NoisyChairs.v",
                "Keeping.v": "research/frame/Keeping.v"})
SIDES, ROOM = "ch00_two_sides", "ch00_free_room"
for name in first.MODULES[:-1] + (SIDES, ROOM):
    SOURCES[name + ".v"] = f"monograph/checks/{name}.v"
SOURCES["PointCheck.v"] = "research/frame/PointCheck.v"
# Local imports must precede the two new proof files.
COMPILE = [x for x in SOURCES if x not in ("PointCheck.v", "Keeping.v")] + [
    "PointCheck.v", "Keeping.v"]
EXAMPLES = first.MODULES[:4] + (SIDES, ROOM)
POINT, ROAD, ALONE = first.POINT, first.ROAD, first.ALONE
names = first.names
SPARE = "Spare.exact"
SPREAD = {"Chairs.no_entry", "Spread.room", "Spread.two", "NoisyChairs.noisy_chairs"}
SHORT = "X:thiele_machine_math_spec:"
KEPT = SHORT + "spec:pt-"
REMARK = SHORT + "remark-after-spec:pt-kept-point"

proofs = {
    "17": names(POINT, "a_line_has_endless_room")
          | names(ROOM, "a_known_start_needs_exactly_a_spare_room_outside",
                  "no_finite_outside_has_a_spare_room", "keep_never_forgets_and_moves_like_going_in")
          | names(ALONE, "with_endless_room_outside_it_shuts_and_loses_nothing") | {SPARE},
    "18": names(ROOM, "shutting_both_roads_doubles_the_outside", "the_outside_needs_twice_the_room",
                "keep_fills_exactly_twice_the_room",
                "a_known_shut_kept_by_one_rule_takes_a_fresh_outside_every_tick"),
    "18a": names(SIDES, "at_the_edge_it_is_the_same_step", "the_road_goes_in", "one_more_dot_every_tick")
           | names("Keeping", "list_recovers"),
    "18b": names(SIDES, "at_the_edge_it_is_the_same_step", "a_point_alone_shuts", "shut_it_stays_shut")
           | names("Keeping", "two_slips_look_alike"),
    "18c": names(SIDES, "nothing_is_lost", "the_road_goes_in", "the_before_is_what_is_in",
                 "in_and_out", "kept_dots_nothing_is_lost", "one_more_dot_every_tick",
                 "one_level_per_tick", "OpenOrigin.prefix_shut")
           | names("Keeping", "list_recovers", "distinct_times", "list_length", "string_distinct_times"),
    "18d": names(SIDES, "a_point_alone_shuts", "shut_it_stays_shut", "an_open_edge_never_comes_back",
                 "nothing_is_lost") | names("Keeping", "string_keeps", "list_keeps"),
    "18e": names(SIDES, "the_point_with_the_way_in_stopped")
           | names(ROAD, "point_with_finite_outside_never_shuts", "settled_needs_endless_room"),
    "18f": names(SIDES, "plain_room_would_do") | names("Keeping", "clock_decoder")
           | names(ALONE, "with_endless_room_outside_it_shuts_and_loses_nothing"),
    "18g": names(SIDES, "at_the_edge_it_is_the_same_step", "nothing_is_lost",
                 "with_the_way_in_stopped_two_land_on_one") | names("Keeping", "finite_collision"),
    "18h": names(SIDES, "an_open_dot_has_no_before", "what_has_a_before")
           | names("Keeping", "list_recovers", "no_list_predecessor"),
    "18i": names(SIDES, "sliding_reaches_every_way", "sliding_loses_nothing",
                 "after_k_ticks_the_dot_is_what_sat_k_places_out")
           | names("Keeping", "window", "window_forever"),
    "19b": SPREAD | names(ROOM, "shutting_both_roads_doubles_the_outside",
                          "a_known_shut_kept_by_one_rule_takes_a_fresh_outside_every_tick"),
    "20": names("Keeping.Price", "unit_price") | names(POINT, "the_point_is_a_thiele_machine"),
    "21": names(POINT, "the_tally_does_not_keep_the_road") | names("Keeping.Price", "two_slips"),
    "22": names(POINT, "the_point_is_a_thiele_machine", "at_price_zero_it_is_not_a_thiele_machine",
                "the_toll_inside_the_point_is_the_merge_price", "the_charge_lands_on_a_merge"),
    "23": names(POINT, "the_point_read_shut_or_not_is_the_latch", "one_way_to_be_is_not_a_thiele_machine",
                "flat_is_not_thiele") | names("Kernel.AxThiele", "no_one_state_member"),
    "24": names(POINT, "a_clock_asked_if_it_has_ticked_is_the_point", "going_up_pays_in_room")
          | names("Keeping.Price", "clock_hole") | {SPARE},
    "25": names(POINT, "a_clock_that_ticks_the_same_on_both_roads_keeps_nothing")
          | names(ALONE, "the_forgotten_road_is_kept_outside"),
    "26": names(POINT, "every_thiele_machine_asked_yes_or_no_has_the_latch_move")
          | names("Kernel.AxThiele", "two_point_member_raising_move"),
    "26b": names("Keeping", "report_alone") | names(ALONE, "the_forgotten_road_is_kept_outside")
           | names(POINT, "with_its_edge_open_a_point_reads_as_nothing"),
}
CLAIMS = {f"L-P{k}": v for k, v in proofs.items()}
CLAIMS.update({
    KEPT + "room": proofs["17"] | proofs["18"],
    KEPT + "kept": proofs["18a"],
    KEPT + "any-kept": proofs["18g"] | proofs["18c"] | proofs["18h"],
    KEPT + "kept-point": set.union(*(proofs["18" + k] for k in "bcdefghi")),
    REMARK: proofs["18c"] | proofs["18d"] | proofs["18e"] | proofs["18f"] | {"Keeping.yes_forever"},
    KEPT + "thesis": proofs["19b"] | proofs["18h"] | {"Spread.missing"},
    KEPT + "price": proofs["20"],
    KEPT + "thiele": proofs["20"] | proofs["21"] | proofs["22"],
    KEPT + "latch": proofs["23"] | proofs["24"] | proofs["25"],
    KEPT + "every": proofs["26"],
    SHORT + "spec:outside-room": {"Spread.outside"} | names(
        ROOM, "k_ways_need_k_times_the_room", "a_pile_lands_on_as_many_outside_states_as_it_had"),
})
LEAN = {"Spare": ("exact",), "Spread": ("room", "two", "outside", "missing"),
        "Chairs": ("no_entry", "back", "inverse", "support")}


def check_lean(module, output):
    reports = []
    for name in LEAN[module]:
        full = module + "." + name
        suffix = ("does not depend on any axioms" if full == "Spread.outside"
                  else "depends on axioms: [propext, Classical.choice, Quot.sound]")
        reports.append(f"'{full}' {suffix}")
    if reports != output.splitlines():
        raise ValueError(f"{module}: unexpected Lean assumptions or missing report")
    return names(module, *LEAN[module])


def read_coq(tmp):
    proofs = sorted(n for n in set.union(*CLAIMS.values()) if n.split(".")[0] not in LEAN)
    modules = [ROOM, SIDES, POINT, ROAD, ALONE, "Keeping", "NoisyChairs", "Kernel.AxThiele"]
    (tmp / "KeepingReports.v").write_text(
        "Require " + " ".join(modules) + ".\n" +
        "".join(f"Print Assumptions {n}.\n" for n in proofs))
    result = subprocess.run(["coqc", "-q", "-Q", "Kernel", "Kernel", "KeepingReports.v"],
                            cwd=tmp, check=True, text=True, stdout=subprocess.PIPE)
    if result.stdout.splitlines() != ["Closed under the global context"] * len(proofs):
        raise ValueError("Missing report or open assumption in the history proofs")
    return set(proofs)


def replay():
    with tempfile.TemporaryDirectory(prefix="kept-") as work:
        tmp = Path(work)
        (tmp / "Kernel").mkdir()
        for target in COMPILE:
            (tmp / target).write_bytes((ROOT / SOURCES[target]).read_bytes())
            subprocess.run(["coqc", "-q", "-Q", "Kernel", "Kernel", target],
                           cwd=work, check=True, stdout=subprocess.DEVNULL)
        checked = first.closed_reports(tmp) | read_coq(tmp)
        subprocess.run(["coqchk", "-silent", "-Q", "Kernel", "Kernel",
                        *first.MODULES, SIDES, ROOM, "Keeping", "NoisyChairs", "Kernel.AxThiele"],
                       cwd=work, check=True)
        for module in EXAMPLES:
            result = subprocess.run([sys.executable, str(first.CHECKS / (module + ".py"))],
                                    cwd=work, check=True, text=True, stdout=subprocess.PIPE)
            first.check_examples(module, result.stdout)
        for module in LEAN:
            result = subprocess.run(["lake", "env", "lean", "--root", str(HERE),
                                     str(HERE / (module + ".lean"))],
                                    cwd=ROOT / "monograph/checks/lean", check=True,
                                    text=True, stdout=subprocess.PIPE)
            checked.update(check_lean(module, result.stdout))
    return [key for key, needed in {**first.CLAIMS, **CLAIMS}.items() if needed and needed <= checked]


if __name__ == "__main__":
    print(*replay(), sep="\n")
