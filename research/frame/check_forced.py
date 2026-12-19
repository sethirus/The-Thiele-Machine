"""Replay Forced.v: the price a machine's own table forces.

The file reads the price off the table (1 on a move that sends two
states to one, 0 otherwise) and proves that in finite room this price
is a toll, is the least price covering every merge, and falls on a
wipe the toll leaves free.  The least number of tickets that covers a
press is the most states the move sends to one.  Without the bound on
room a rise with no merge takes a new place at every press.
"""

import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from . import check_root

HERE = Path(__file__).resolve().parent
RESULTS = (
    "a_rise_with_no_merge_takes_a_new_place",
    "a_kept_rising_reading_is_enough",
    "forced_is_the_least_price",
    "the_card_covers_the_table_on_rises",
    "the_point_needs_no_price_on_its_card",
    "with_the_card_as_written_the_point_is_not_one",
    "the_toll_lets_a_wipe_go_free",
    "the_table_prices_the_wipe",
    "smoothing_merges_and_raises_nothing",
    "the_clock_takes_a_new_place_every_tick",
    "the_tickets_a_press_needs",
    "free_exactly_when_one_ticket_covers",
    "a_closing_needs_two_tickets",
    "keeping_and_wiping_at_once_takes_two_bits",
    "a_machine_that_stops_is_a_thiele_machine",
    "stopping_sends_two_states_to_one",
    "a_fresh_start_sends_the_whole_room_to_one",
    "a_fresh_start_needs_a_ticket_for_every_state",
    "a_question_keeps_its_answer",
    "a_rise_is_a_question_answered",
    "a_machine_settles_exactly_when_a_question_does",
    "a_thiele_machine_is_a_machine_that_holds_a_point",
    "halting_sends_two_states_to_one_in_any_room",
)
STATED = (
    "Definition forced_cost (i : In') : nat := if merges i then 1 else 0.",
    "ax_grows (X:=X) -> ax_distinction X starts -> ax_thiele forced starts.",
    "ax_merging_priced (mk_axsys A P St In' step c read) <->\n"
    "  forall i, forced_cost i <= c i.",
    "ax_grows (X:=X) -> ax_step_injective X i -> ax_exits (X:=X) s i ->\n"
    "  forall a b, a < b -> press i a s <> press i b s.",
    "mk_axsys bool two_pre dot shut settle (fun _ => 0) answered.",
    "ax_thiele (forced point dots dot_dec) (fun d => d = blank).",
    "~ ax_thiele point (fun d => d = blank).",
    "ax_cost bool two_pre wiping wipe = 0.",
    "forced_cost wiping pairs pair_dec wipe = 1 /\\",
    "(forall s, g s < k) /\\ forall a b, step a i = step b i -> g a = g b -> a = b.",
    "(exists g, covers i k g) <-> fan i <= k.",
    "forced_cost i = 0 <-> fan i <= 1.",
    "fan point dots dot_dec say_yes = 2 /\\ fan point dots dot_dec say_no = 2.",
    "fan both pairs pair_dec tt = 4 /\\ Nat.log2_up (fan both pairs pair_dec tt) = 2.",
    "mk_axsys bool two_pre T J go (fun _ => 0) stopped.",
    "Hypothesis stays : forall s i, stopped s = true -> stopped (go s i) = true.",
    "starts s /\\ stopped s = false /\\ stopped (ax_run (X:=stopping) tr s) = true.",
    "ax_thiele (forced stopping every same) starts.",
    "exists i a b, a <> b /\\ go a i = go b i.",
    "(forall s, step s i = s0) -> fan i = length all.",
    "((exists g, covers i k g) <-> length all <= k).",
    "ax_grows (X:=X) -> ax_grows (X:=ax_view X a).",
    "ax_exits (X:=X) s i -> exists a, ax_exits (X:=ax_view X a) s i.",
    "ax_distinction X starts <-> exists a, ax_distinction (ax_view X a) starts.",
    "(ax_thiele (forced X all eq_dec) starts <->\n"
    "   exists a, ax_thiele (forced (ax_view X a) all eq_dec) starts).",
    "Hypothesis put : forall s i, halted s = true -> go s i = s.",
    "halted s = false -> halted (goes tr s) = true ->\n"
    "  exists i a b, a <> b /\\ go a i = go b i.",
)
BANNED = ("Axiom", "Admitted", "Parameter", "Conjecture")
KEY = "Forced: %d results closed under the global context; coqchk passed."


def source():
    return (HERE / "Forced.v").read_text(encoding="utf-8")


def stated(text):
    asked = tuple(line.split()[2].rstrip(".") for line in text.splitlines()
                  if line.startswith("Print Assumptions "))
    if asked != RESULTS:
        raise RuntimeError(f"results asked about: {asked}")
    for word in BANNED:
        if word in text:
            raise RuntimeError(f"the source declares an assumption: {word}")
    for piece in STATED:
        if piece not in text:
            raise RuntimeError(f"statement changed: {piece}")


def compile_forced(tmp, coqc, text):
    (tmp / "Forced.v").write_text(text, encoding="utf-8")
    done = subprocess.run([*coqc, "Forced.v"], cwd=tmp, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return done.returncode, done.stdout


def check(tmp, coqc=None):
    text = source()
    stated(text)
    coqc = coqc or check_root.prepare(tmp)
    code, report = compile_forced(tmp, coqc, text)
    if code or report.splitlines() != ["Closed under the global context"] * len(RESULTS):
        raise RuntimeError(report)
    subprocess.run(["coqchk", "-silent", "-R", "kernel", "Kernel", "Forced"],
                   cwd=tmp, check=True)
    print(KEY % len(RESULTS), flush=True)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="forced-") as directory:
        check(Path(directory))
    sys.exit(0)
