"""Primary source for 109b, the tape definition and the two readings."""
from base64 import b64decode
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
PDF = "a126650c315e998ba96ea8248a60bde0afe60fec3e810acfc2b6c70d3b0e9f36"
BLOB = "f1c25ebd86112e035123f0b87fda26263f5eb833"


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def scan(data):
    require(sha256(data).hexdigest() == PDF, "changed scan")
    pages = subprocess.check_output(
        ["pdftotext", "-layout", "-f", "1", "-l", "6", "-", "-"], input=data
    ).decode().split("\f")
    for page, words in [(231, "it erases the scanned symbol"),
                        (232, "only be these rough notes"),
                        (232, "printed by it which are of the first kind"),
                        (233, "no possible move"),
                        (235, "convention of writing the figures only on alternate squares")]:
        require(words in " ".join(pages[page - 230].split()), f"scan p. {page}")


def run(table, ticks):
    tape, prints = {}, []
    head, state = 0, "b"
    for _ in range(ticks):
        move = table.get((state, tape.get(head)))
        if move is None:
            break
        state, symbol, delta = move
        if symbol is None:
            tape.pop(head, None)
        else:
            tape[head] = symbol
            prints.append(symbol)
        head += delta
    return state, head, tape, "".join(prints)


def replay():
    for name in ("monograph", "thiele_machine_math_spec"):
        text = " ".join((ROOT / "monograph" / (name + ".tex")).read_text().split())
        for quote in ("It will only be these rough notes which will be liable to erasure",
                      "the subsequence of the symbols printed by it which are of the first kind"):
            require(quote in text, name)
    # Section 3, first table. On these blank E squares R preserves blank.
    table = {("b", None): ("c", "0", 1), ("c", None): ("e", None, 1),
             ("e", None): ("f", "1", 1), ("f", None): ("b", None, 1)}
    for n in range(17):
        require(run(table, 4*n) == ("b", 4*n, {2*i: str(i % 2) for i in range(2*n)},
                                    "01"*n), "table I")
    # A different table. Print, return to the marked square, erase and stop.
    erase = {("b", None): ("c", "0", 1), ("c", None): ("e", None, -1),
             ("e", "0"): ("f", None, 0)}
    require(run(erase, 4) == ("f", 0, {}, "0"), "tape versus history")
    require(run({("b", None): ("b", None, 0)}, 12) == ("b", 0, {}, ""),
            "a running machine can remain silent")
    report = subprocess.check_output([sys.executable, "monograph/checks/ch23_shown.py"],
                                     cwd=ROOT, text=True)
    require(report.splitlines()[-1] == "failures: 0 []", "Chapter 23")
    print("X:thiele_machine_math_spec:spec:turing")
    print("X:thiele_machine_math_spec:spec:turing-record")
    print("L-109b")


if __name__ == "__main__":
    if "--online" in sys.argv:
        response = subprocess.check_output(
            ["gh", "api", f"repos/borb-pdf/borb-pdf-corpus/git/blobs/{BLOB}"])
        scan(b64decode(json.loads(response)["content"]))
    replay()
