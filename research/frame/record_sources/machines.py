"""Check the cited scans, and replay the graph equivalence with Coq 8.18."""
import argparse
import json

from base64 import b64decode
from hashlib import sha256
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

from .verify import check_files

UND = "8880e198bdc44cba1bd901f1fee701a95fc440ae"
SCANS = {
    "definability": ("kylehg/church-turing",
                     "2af431a0725099da6f5268b7bb39bc5d5026cc40",
                     "20cb138b28a1ed1f9864ed41add3ec17d105b7ca11d09ef37804a4ee7f3e7701",
                     {2: ("functions of Church and the general recursive", "already available"),
                      3: ("properly-formed formula", "represent the natural numbers"),
                      9: ("figures before the first",),
                      10: ("No attempt is being made to give a formal proof",
                           "Recursiveness of computable functions"),
                      12: ("since the last", "complete configuration")}),
    "church": ("smallyunet/valuable-paper-backup",
               "25e66116b11332f6b1b57a64e15b0b7154122a5d",
               "3e683416eaeb934d0a8daee9739f0211ba395e6e0973ac24c2b9588c330a7c25",
               {3: ("contains an occurrence of x as a free variable in M",),
                4: ("the bound variables in M are distinct",),
                5: ("each independent variable is the class of positive integers",),
                12: ("XVI.", "Details of its proof are due to Kleene",
                     "omitting the requirement")}),
    "snapshots": ("papers-we-love/papers-we-love",
                  "1498b8c32b118846b356fbd03e00a60bc334827c",
                  "285e71bf56470620ff6080be39a416ea5de0ec855750983f50471712226b1d6a",
                  {2: ("stable property", "for all global states", "reachable from global state")}),
    "numbers": ("borb-pdf/borb-pdf-corpus",
                "f1c25ebd86112e035123f0b87fda26263f5eb833",
                "a126650c315e998ba96ea8248a60bde0afe60fec3e810acfc2b6c70d3b0e9f36",
                {2: ("it erases the scanned symbol",),
                 4: ("a finite number of symbols of the first kind", "circle-free"),
                 5: ("keep the place", "are erased"),
                 19: ("ever prints a given symbol",),
                 34: ("and its converse are proved below in outline", "assumed without proof")}),
}


def pages(name, raw):
    _, _, digest, locations = SCANS[name]
    if sha256(raw).hexdigest() != digest:
        raise ValueError(f"{name} scan changed")
    text = check_output(["pdftotext", "-layout", "-", "-"], input=raw).decode().split("\f")
    for n, markers in locations.items():
        page = text[n-1]
        # The 1937 scan has machine-readable text only on the JSTOR cover.
        if name == "definability":
            image = check_output(["pdftoppm", "-f", str(n), "-singlefile",
                                  "-scale-to", "1800", "-png", "-"], input=raw)
            page = check_output(["tesseract", "stdin", "stdout", "-l", "eng"],
                                input=image).decode()
        normalized = " ".join(page.split())
        if any(phrase not in normalized for phrase in markers):
            raise ValueError(f"Check {name} page {n}")
    print(name, "verified pages", *locations)


TEXTS = {
    "point": ("PerseusDL/canonical-greekLit", "a0ba24d352ce6fdd1c356ae1e6fdce3bf31221d0",
              "data/tlg1799/tlg001/tlg1799.tlg001.perseus-eng2.xml", {
                  9: "Thomas Little Heath", 121: "that which has no part",
                  218: "straight line from any point to any point",
                  235: "less than two right angles", 242: "equal to the same thing",
                  253: "<head>4</head>", 254: "Things which coincide",
                  361: "be applied to the triangle", 367: "the whole triangle"}),
    "pointland": ("GITenberg/Flatland--A-Romance-of-Many-Dimensions--Illustrated-_201",
                  "37e64e10eda139f087c447de0fbae8eae0529889", "201.txt", {
                      3488: "Section 20.", 3531: "realm of Pointland",
                      3572: "King of Pointland", 3584: "he accepts them as his own"}),
    "being": ("theding0x/red-vault", "36edc65a13961bea55506a7e74c842cb15291196",
              "reference/archive/hegel/works/hl/hlbeing.md", {
                  41: "A Being", 49: "B Nothing", 57: "C Becoming",
                  59: "Unity of Being and Nothing", 61: "§ 134"}),
    "recurrence": ("psu13/arxiv-psu", "639173e5b21dcfd287bc2190ff1ffa38a3dcd575",
                   "1702.00850/boltzmann.tex", {
                       80: "Why Boltzmann Brains Are Bad", 82: "Sean M. Carroll",
                       182: "It was Zermelo", 752: "zermelo1", 753: "485 (1896)"}),
    "reductions": ("uds-psl/coq-library-undecidability", UND,
                   "theories/Synthetic/Models_Equivalent.v", {
                       23: "Theorem equivalence", 24: "TM_computable R -> BSM_computable R",
                       25: "BSM_computable R -> MM_computable R",
                       26: "MM_computable R -> FRACTRAN_computable R",
                       27: "Diophantine' R", 28: "functional R -> MuRec_computable R",
                       29: "MuRec_computable R -> L_computable R",
                       30: "L_computable R -> MMA_computable R",
                       31: "MMA_computable R -> TM_computable R"}),
}


def evidence(online=False):
    record = json.loads(Path(__file__).with_suffix(".json").read_text(encoding="utf8"))
    check_files(record["texts"], online, TEXTS)
    if record["scans"] != json.loads(json.dumps(SCANS)):
        raise ValueError("Scan or page evidence changed")
    if online:
        scans()


def scans():
    for name, (repo, blob, _, _) in SCANS.items():
        raw = check_output(["gh", "api", f"repos/{repo}/git/blobs/{blob}", "--jq", ".content"])
        pages(name, b64decode(raw))


PROOF = r"""
From Undecidability Require Import TM.TM MinskyMachines.MM L.L
    L.Util.ClosedLAdmissible Synthetic.Models_Equivalent.

Theorem three_models k (R : Vector.t nat k -> nat -> Prop) :
  (TM_computable R <-> MM_computable R) /\
  (TM_computable R <-> L_computable_closed R).
Proof.
  destruct (@equivalence k R) as (a & b & c & d & e & f & g & h).
  rewrite (@L_computable_can_closed k R).
  split; split; intro x.
  - exact (b (a x)).
  - exact (h (g (f (e (d (c x)))))).
  - exact (f (e (d (c (b (a x)))))).
  - exact (h (g x)).
Qed.
Print Assumptions three_models.
"""


def equivalence(root):
    root = root.resolve()
    def git(*args):
        return check_output(["git", *args], cwd=root, text=True).strip()
    if git("rev-parse", "HEAD") != UND or git("status", "--porcelain", "--untracked-files=no",
                                             "--", "theories"):
        raise ValueError("Use the pinned Coq 8.18 source without tracked modifications")
    with TemporaryDirectory() as tmp:
        path = Path(tmp, "Compare.v")
        path.write_text(PROOF, encoding="utf8")
        args = ["-Q", str(root / "theories"), "Undecidability"]
        report = check_output(["coqc", "-q", *args, path.name], cwd=tmp, text=True)
        print(report, end="", flush=True)
        run(["coqchk", "-silent", "-bytecode-compiler", "yes", *args, "Compare"],
            cwd=tmp, check=True)
        if report.strip() != "Closed under the global context":
            raise ValueError("Inspect the assumptions of the equivalence")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--online", action="store_true")
    parser.add_argument("--library", type=Path)
    options = parser.parse_args()
    if not (options.online or options.library):
        parser.error("Supply --online or --library or both")
    if options.online:
        evidence(True)
    if options.library:
        equivalence(options.library)
