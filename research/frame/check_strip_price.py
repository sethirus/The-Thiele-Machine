"""Replay StripPrice.v: the strip game's card against the strip game's table.

RootStrip.v writes the price of each move by hand.  The file replayed
here proves, for any number of slots, that on good boards a move with 0
on its card is one to one, that a move with 1 on its card which changes
some good state sends two different good states to one, and that a paid
lift never sends three good boards to one.  It also proves where the
card says 1 and the table says 0: on the moves that change nothing.
"""

import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from . import check_root_strip

HERE = Path(__file__).resolve().parent
RESULTS = (
    "a_free_move_merges_no_good_boards",
    "off_the_good_boards_a_free_move_merges",
    "good_boards_stay_good",
    "a_paid_lift_merges",
    "a_paid_lift_merges_only_pairs",
    "a_paid_lift_sends_no_three_to_one",
    "the_card_price_is_the_table_price",
    "the_table_prices_exactly_the_priced_moves_that_act",
    "a_lift_acts_from_square_two",
    "commit_acts_when_the_answer_fits",
    "the_card_charges_an_idle_lift",
)
STATED = (
    "Theorem a_free_move_merges_no_good_boards k a b :\n"
    "  good sp a -> good sp b -> flip sp k a = flip sp k b -> a = b.",
    "Theorem off_the_good_boards_a_free_move_merges :\n"
    "  [1; 1] <> [1] /\\ flip sp 1 [1; 1] = flip sp 1 [1].",
    "Theorem good_boards_stay_good c m : good sp c -> good sp (board_move sp c m).",
    "Theorem a_paid_lift_merges k : 1 <= sp -> 2 <= k ->\n"
    "  exists a b, good sp a /\\ good sp b /\\ a <> b /\\\n"
    "    board_move sp a (Merge k) = board_move sp b (Merge k).",
    "Theorem a_paid_lift_merges_only_pairs k a b : good sp a -> good sp b ->\n"
    "  board_move sp a (Merge k) = board_move sp b (Merge k) ->\n"
    "  a = b \\/ (In k b /\\ a = del k b) \\/ (In k a /\\ b = del k a).",
    "Theorem a_paid_lift_sends_no_three_to_one k a b c :\n"
    "  good sp a -> good sp b -> good sp c ->\n"
    "  board_move sp a (Merge k) = board_move sp b (Merge k) ->\n"
    "  board_move sp b (Merge k) = board_move sp c (Merge k) ->\n"
    "  a = b \\/ b = c \\/ a = c.",
    "Notation card := (ax_cost bool two_pre (strip sp N)).",
    "Notation press := (ax_step bool two_pre (strip sp N)).",
    "Definition good_state (s : list nat * bool) : Prop := good sp (fst s).",
    "Definition one_to_one (x : xmove) : Prop :=\n"
    "  forall s t, good_state s -> good_state t -> press s x = press t x -> s = t.",
    "Definition two_to_one (x : xmove) : Prop :=\n"
    "  exists s t, good_state s /\\ good_state t /\\ s <> t /\\ press s x = press t x.",
    "Definition acts (x : xmove) : Prop :=\n"
    "  exists s, good_state s /\\ press s x <> s.",
    "Theorem the_card_price_is_the_table_price x :\n"
    "  (card x = 0 -> one_to_one x) /\\ (card x = 1 -> acts x -> two_to_one x).",
    "Theorem the_table_prices_exactly_the_priced_moves_that_act x :\n"
    "  two_to_one x <-> card x = 1 /\\ acts x.",
    "Theorem a_lift_acts_from_square_two k :\n"
    "  acts (Pebble (Merge k)) <-> 1 <= sp /\\ 2 <= k.",
    "Theorem commit_acts_when_the_answer_fits :\n"
    "  acts Commit <-> 1 <= sp /\\ 1 <= N.",
    "Theorem the_card_charges_an_idle_lift k : k < 2 ->\n"
    "  card (Pebble (Merge k)) = 1 /\\ forall s, press s (Pebble (Merge k)) = s.",
)
BANNED = ("Axiom", "Admitted", "Parameter", "Hypothes", "Conjecture")
KEY = "StripPrice: %d results closed under the global context; coqchk passed."


def source():
    return (HERE / "StripPrice.v").read_text(encoding="utf-8")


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


def prepare(tmp):
    """Compile the kernel, the root, the game files and the strip machine."""
    coqc = check_root_strip.prepare(tmp)
    strip = (HERE / "RootStrip.v").read_text(encoding="utf-8")
    code, report = check_root_strip.compile_strip(tmp, coqc, strip)
    if code:
        raise RuntimeError(report)
    return coqc


def compile_price(tmp, coqc, text):
    (tmp / "StripPrice.v").write_text(text, encoding="utf-8")
    done = subprocess.run([*coqc, "StripPrice.v"], cwd=tmp, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return done.returncode, done.stdout


def check(tmp, coqc=None):
    text = source()
    stated(text)
    coqc = coqc or prepare(tmp)
    code, report = compile_price(tmp, coqc, text)
    if code or report.splitlines() != ["Closed under the global context"] * len(RESULTS):
        raise RuntimeError(report)
    subprocess.run(["coqchk", "-silent", "-R", "kernel", "Kernel", "StripPrice"],
                   cwd=tmp, check=True)
    print(KEY % len(RESULTS), flush=True)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="strip-price-") as directory:
        check(Path(directory))
    sys.exit(0)
