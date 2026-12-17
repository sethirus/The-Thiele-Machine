"""Recheck the secondary description of the matrix game. No priority claim."""
import json
import sys
from pathlib import Path

from research.frame.record_sources.verify import check_files

SOURCES = {
    "author": (
        "kozyakin/kozyakin.github.io",
        "6e21e607a85682845ea1358bd45db2828c7ebf96",
        "en/publications.html",
        {900: "10.4230/LIPIcs.STACS.2016.11", 1012: "10.48550/arXiv.1506.04885"},
    ),
    "atlas": (
        "facebookresearch/atlas-lean",
        "37170f320020609a80ef343ebe3b2bbc143e4305",
        "graph/roadmap/TheoryOfComputation/omega-automata-and-games/quantitative-games/matrix-multiplication-games/matrix-multiplication-games.md",
        {8: "limsup", 11: "any other norm", 13: "independent row uncertainty",
         25: "1506.04885v3"},
    ),
}


def check(online=False):
    check_files(json.loads(Path(__file__).with_suffix(".json").read_text()), online, SOURCES)


if __name__ == "__main__":
    check("--online" in sys.argv)
