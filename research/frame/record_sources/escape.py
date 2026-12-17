"""Check the high-barrier convention, prefactor and exact integral sign."""
import argparse
import json
from pathlib import Path
from subprocess import check_output

if __package__:
    from .verify import ROOT, check_files
else:
    from verify import ROOT, check_files

SOURCES = {
    "bibliography": ("cboettig/noise-phenomena", "81353ba0c69ecf40f7a5201542352cf1c5e61614",
                     "paper/refs.bib", {
                         1018: "Brownian motion in a field of force", 1019: "{7}",
                         1022: "10.1016/S0031-8914(40)90098-2", 1023: "{4}",
                         1025: "Physica", 1026: "Kramers, H. A.", 1028: "1940", 1029: "284--304"}),
    "integral": ("benjaminwolba/stochastic-processes", "18b0afd208551167c0491d9a59f231714df4f9d9",
                 "Lectures_Notes_Stochastic_Processes.tex", {
                     28: "Benjamin Wolba", 1613: r"D v' - \frac{U'}{\gamma}v",
                     1619: r"\dv{x_1}", 1631: r"\int_{-\infty}", 1636: "Kramers Escape",
                     1639: r"\beta \Delta E \gg 1", 1645: r"\gamma/\tau_a",
                     1651: r"-\gamma/\tau_b", 1669: r"\exp(\beta \Delta E)",
                     1675: r"\exp(-\beta \Delta E)"}),
    "cubic": ("papadeiv/Research", "7c01465f2c151f4521d41d30c4b7073a8855bfe9",
              "proc_r_soc_a/doc/main.tex", {
                  33: "Davide Papapicco", 178: r"\sqrt{2D}", 180: "x^3", 188: r"\frac43",
                  192: r"\gg D", 197: r"\inf", 206: "Kramers formula",
                  209: "2\\pi", 210: r"\sqrt{-\mu}"}),
}


def sources(online=False):
    check_files(json.loads(Path(__file__).with_suffix(".json").read_text()), online, SOURCES)


def proof():
    src = ROOT / "research/frame/Escape.lean"
    out = check_output(["lake", "env", "lean", str(src)],
                       cwd=ROOT / "monograph/checks/lean", text=True)
    expected = [f"'Escape.{k}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for k in ("positiveWait", "positiveRate", "nonzero", "small", "highFriction")]
    if out.splitlines() != expected:
        raise ValueError("Unexpected escape assumptions " + out)
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--online", action="store_true")
    sources(parser.parse_args().online)
    print(proof(), end="")
    print("L-103")
