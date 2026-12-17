"""Replay the fixed-level argument and verify its cited conventions."""
import argparse
from base64 import b64decode
from hashlib import sha256
import json
from pathlib import Path
from subprocess import check_output

if __package__:
    from .verify import ROOT, check_files
else:
    from verify import ROOT, check_files

CLAY = "lean-dojo/LeanMillenniumPrizeProblems"
CLAY_REV = "603053dc267cf3efe422f438eb78098c0ececd6f"
BLOB = "ff6de8f14f52107ef16ddcea4e6255c3a819ab0b"
DIGEST = "018f3d473d16c35e807e8cdfbd0bed3ccf7a56452e3e10c6b1d84b56eaf2cf59"
ATLAS = "facebookresearch/atlas-lean", "37170f320020609a80ef343ebe3b2bbc143e4305"
TEXTS = {
    "clay": (CLAY, CLAY_REV, "scripts/clay_refs.py", {54: "PVersusNP", 56: "pvsnp.pdf", 58: DIGEST}),
    "history": ("fortnow/AI-Papers", "d7a0e31ea7847a36bd255226119a2f0e0015c2b3",
                "ph-like-ah-oracle.tex", {37: "Lance Fortnow", 91: "Meyer and Stockmeyer",
                94: "Wrathall", 95: "alternating", 96: "bounded quantifiers",
                1276: "Meyer", 1277: "regular expressions", 1280: "1972"}),
    "classes": (*ATLAS, "MathlibExt/Computability/Complexity.lean",
                {234: "def P", 235: "IsPolyTime", 247: "def NP", 248: "Polynomial",
                 249: "IsPolyTime", 250: "w.length"}),
    "levels": (*ATLAS, "CSLibExt/Computability/Complexity/Classes.lean",
               {432: "def AltQuant", 434: "| 0", 436: "w.length", 439: "w.length",
                449: "def SigmaK", 451: "AltQuant", 472: "def PH"}),
    "collapse": (*ATLAS, "CSLibExt/Complexity/KeyTheorems/PHCollapse.lean",
                 {413: "polyBoundedExists", 418: "boundWord", 476: "polyBoundedExists",
                  478: "compl_mem_P", 531: "ph_collapses", 533: "PH ="}),
}
PAGES = {
    1: "The P versus NP problem is to determine",
    2: "a polynomial-time checking relation",
    8: "languages in the polynomial hierarchy",
    9: "the polynomial hierarchy collapses to P",
}


def sources(online=False):
    data = json.loads(Path(__file__).with_suffix(".json").read_text(encoding="utf8"))
    check_files(data["texts"], online, TEXTS)
    if data["pages"] != {str(i): s for i, s in PAGES.items()} or data["blob"] != BLOB:
        raise ValueError("Changed Cook receipt")
    if online:
        pdf = b64decode(check_output(["gh", "api", f"repos/{CLAY}/git/blobs/{BLOB}",
                                      "--jq", ".content"]))
        if sha256(pdf).hexdigest() != DIGEST:
            raise ValueError("Changed Cook PDF")
        pages = check_output(["pdftotext", "-layout", "-", "-"], input=pdf).decode().split("\f")
        for i, marker in PAGES.items():
            if marker not in " ".join(pages[i-1].split()):
                raise ValueError(f"Check Cook page {i}")


def proof():
    src = ROOT / "research/frame/Hierarchy.lean"
    out = check_output(["lake", "env", "lean", str(src)],
                       cwd=ROOT / "monograph/checks/lean", text=True)
    expected = ["'FixedLevel.first' does not depend on any axioms",
                "'FixedLevel.dummy' depends on axioms: [propext, Quot.sound]",
                "'FixedLevel.complement' depends on axioms: [propext]"]
    expected.extend(f"'FixedLevel.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                    for name in ("eliminate", "fixed", "collapse", "separate"))
    if out.splitlines() != expected:
        raise ValueError("Unexpected hierarchy assumptions " + out)
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--online", action="store_true")
    sources(parser.parse_args().online)
    print(proof(), end="")
    print("X:thiele_machine_math_spec:spec:bounded-ladder")
    print("L-63c")
