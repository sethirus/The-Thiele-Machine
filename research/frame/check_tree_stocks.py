"""Align the published space theorem with both numbered play checkers."""
from base64 import b64decode
from hashlib import sha256
from pathlib import Path
from shutil import copyfile
import json
import subprocess
import sys
from tempfile import TemporaryDirectory
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[2]
CHECKED = ROOT / "research/uncomputation/tree_clock_tools/checked"
MODULES = (
    ("UniversalCertificationCost", 1), ("ch22_tree_floors", 8),
    ("TreeView", 2), ("Fold", 2), ("Crossing", 1), ("Recover", 1),
    ("Watch", 1), ("Exchange", 10), ("ParentVisit", 3),
    ("ch22_tree_walk", 6), ("TimedVisit", 3), ("TreeStocks", 2), ("TreeTimes", 3),
    ("EarlierTree", 4),
)
# Physical PDF page numbers. Hash the bytes before extracting passages.
SOURCES = [
    ("jakobnordstrom/jakobnordstrom.github.io", "b8be2afde42d62fa19bf9f42dceb68463e06ac00",
     "docs/publications/HardnessApproximationPSPACE_FOCS.pdf",
     "32db6ce0feaf5197bcc8c5972ec38e86d56e13f109a80056376279421c514334",
     [(5, "a reversible pebble removal"), (5, "RPeb (G) = RPebG ({z})"),
      (8, "Theorem 3. Given a single-sink DAG G of fan-in 2"),
      (8, "Theorem 4."), (8, "Then the persistent pebbling price of a pyramid of height h, "
       "as well as of a complete binary tree of height h, is h + g −1 (h)")]),
    ("jakobnordstrom/jakobnordstrom.github.io", "b8be2afde42d62fa19bf9f42dceb68463e06ac00",
     "docs/publications/HardnessApproximationPebbling_FOCS.pdf",
     "6d43ca0e805b5f446387b95cc6abed9ea867495edf36327ba28d45d165377f13",
     [(8, "Theorem 3."), (8, "Theorem 4."),
      (8, "Then the persistent pebbling price of a pyramid of height h")]),
    ("sawlani/sawlani.github.io", "b6d93a59c26e34856568662b8526231eac87696e",
     "RevPebTrees.pdf", "d622f450ebfe6e60fedf1af33466e558d6034bf7d67ac527c9b783ef18fa1352",
     [(1, "April 19, 2016"), (4, "The number m is called the time"),
      (5, "maximum number of nodes in any root to leaf path"),
      (10, "Theorem 17 There exists an optimal pebbling"),
      (10, "t(h) ≤ 2 [t(h − 1) + t(h − 2) + . . . + t(log(h) + 1)]"
           " + (2h − log(h) + 1)3 log(h) ≤ 2ht(h − 1) + (2h − log(h) + 1)3 log(h)"), (14, "We conclude with the following open problems"),
      (14, "an optimal pebbling for complete binary trees"), (14, "steps for a fixed k")]),
]


def scan(data, digest, anchors):
    if sha256(data).hexdigest() != digest:
        raise ValueError("Wrong edition")
    pages = subprocess.check_output(["pdftotext", "-layout", "-", "-"], input=data)
    parts = pages.decode().split("\f")
    for page, words in anchors:
        if words not in " ".join(parts[page-1].split()):
            raise ValueError((page, words))


def online():
    for repo, rev, name, digest, anchors in SOURCES:
        try:
            raw = subprocess.check_output(["gh", "api", f"repos/{repo}/contents/{name}?ref={rev}"], stderr=subprocess.DEVNULL)
            data = b64decode(json.loads(raw)["content"])
        except (OSError, subprocess.CalledProcessError):
            # The same file at the same pinned revision from the public raw host.
            with urlopen(f"https://raw.githubusercontent.com/{repo}/{rev}/{name}", timeout=120) as response:
                data = response.read()
        scan(data, digest, anchors)


def source(name):
    if name == "UniversalCertificationCost":
        folder = ROOT / "coq/kernel/nfi"
    elif name.startswith("ch22_"):
        folder = ROOT / "monograph/checks"
    elif name in {"TreeStocks", "TreeTimes", "EarlierTree"}:
        folder = Path(__file__).resolve().parent
    else:
        folder = CHECKED
    return folder / (name + ".v")


def replay():
    with TemporaryDirectory(prefix="stocks-") as path:
        for name, count in MODULES:
            src = source(name)
            copyfile(src, Path(path)/src.name)
            output = subprocess.check_output(["coqc", "-q", "-noglob", src.name],
                                             cwd=path, text=True)
            if output.splitlines() != ["Closed under the global context"] * count:
                raise ValueError((name, output))
        subprocess.run(["coqchk", "-silent", "TreeTimes", "EarlierTree"], cwd=path, check=True)
    for key in ("wide-room", "tree-poly"):
        print("X:thiele_machine_math_spec:spec:" + key)


if __name__ == "__main__":
    if "--online" in sys.argv:
        online()
    replay()
