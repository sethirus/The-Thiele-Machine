"""Replay GraphPrice.v: on the pebble game of any graph without a
self-loop, the card's price is the table's price on every move that acts,
and the tree of every height is such a graph."""

import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from . import check_root_graph

HERE = Path(__file__).resolve().parent
RESULTS = (
    "the_card_price_is_the_table_price",
    "the_table_prices_exactly_the_priced_moves_that_act",
    "a_paid_lift_acts_exactly",
    "commit_acts_exactly",
    "the_tree_card_is_its_table",
)
STATED = (
    "  (graph_cost x = 0 -> one_to_one x) /\\ (graph_cost x = 1 -> acts x -> two_to_one x).",
    "  two_to_one x <-> graph_cost x = 1 /\\ acts x.",
    "  acts (Pebble (Merge v)) <->\n"
    "  1 <= sp /\\ preds v <> [] /\\ exists u, In u (preds v) /\\ preds u <> [].",
    "  acts Commit <-> 1 <= sp /\\ preds target <> [].",
    "Definition good_state (s : list nat * bool) : Prop := ggood preds sp (fst s).",
    "Definition press (s : list nat * bool) (x : xmove) := graph_step preds sp target s x.",
)
BANNED = ("Axiom", "Admitted", "Parameter", "Conjecture", "Hypothesis")
KEY = "GraphPrice: %d results closed under the global context; coqchk passed."


def source():
    return (HERE / "GraphPrice.v").read_text(encoding="utf-8")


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
    coqc = check_root_graph.prepare(tmp)
    for name in ("RootGraph.v", "RootTree.v"):
        shutil.copy(HERE / name, tmp)
        subprocess.run([*coqc, name], cwd=tmp, check=True, stdout=subprocess.DEVNULL)
    return coqc


def compile_text(tmp, coqc, text):
    (tmp / "GraphPrice.v").write_text(text, encoding="utf-8")
    done = subprocess.run([*coqc, "GraphPrice.v"], cwd=tmp, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return done.returncode, done.stdout


def check(tmp, coqc=None):
    text = source()
    stated(text)
    coqc = coqc or prepare(tmp)
    code, report = compile_text(tmp, coqc, text)
    if code or report.splitlines() != ["Closed under the global context"] * len(RESULTS):
        raise RuntimeError(report)
    subprocess.run(["coqchk", "-silent", "-R", "kernel", "Kernel", "GraphPrice"],
                   cwd=tmp, check=True)
    print(KEY % len(RESULTS), flush=True)
    return coqc


if __name__ == "__main__":
    with TemporaryDirectory(prefix="graph-price-") as directory:
        check(Path(directory))
    sys.exit(0)
