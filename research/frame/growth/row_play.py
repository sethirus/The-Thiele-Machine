"""Recheck the secondary description of the matrix game. No priority claim."""
import json
import sys
from pathlib import Path

from research.frame.record_sources.verify import check_files

SOURCES = {
    "bibliography": (
        "kozyakin/JSRbib",
        "87a36792a4f72e9160fe16d416f5999570c4298b",
        "JSR+matprod.bib",
        {995: "hal-01164086", 1002: "10.4230/LIPIcs.STACS.2016.11",
         2393: "10.1137/080723764", 2402: "independent row",
         2403: "bounds coincide", 2404: "joint spectral",
         2405: "largest spectral radius", 2406: "matrices in the set",
         3395: "joint spectral radius of nonnegative matrices", 3402: "2104.13073",
         3407: "10.1016/j.laa.2022.08.029", 3423: "nonnegative integer",
         3424: "n^r", 3425: r"\max", 3426: "n^r",
         9134: "10.1016/j.laa.2007.08.001", 9141: "nonnegative integer entries",
         9144: "bounded", 17749: "10.1016/j.laa.2025.01.013",
         17768: "finite set", 17769: "asymptotically similar",
         17770: "non-integer exponent"},
    ),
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
