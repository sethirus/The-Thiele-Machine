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
        normalized = " ".join(text[n-1].split())
        if any(phrase not in normalized for phrase in markers):
            raise ValueError(f"Check {name} page {n}")
    print(name, "verified pages", *locations)


TEXTS = {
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
