"""Audit the two dial preparations, length on the line and motion on the dome."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "monograph/checks/lean"
SOURCES = {
    "ch19_the_dial": "monograph/checks/ch19_the_dial.v",
    "DialReadout": "research/frame/DialReadout.v",
    "ch23_even_spread": "monograph/checks/ch23_even_spread.v",
    "LengthTest": "research/frame/LengthTest.v",
}
REAL = {"ClassicalDedekindReals.sig_forall_dec",
        "FunctionalExtensionality.functional_extensionality_dep"}
COMPLETE = REAL | {"ClassicalDedekindReals.sig_not_dec"}
CLASSICAL = COMPLETE | {"Classical_Prop.classic"}
# Each entry corresponds to a named Print Assumptions in the pinned file.
ALLOWED = {
    "ch19_the_dial": [set()] * 13,
    "DialReadout": [REAL] * 5,
    "ch23_even_spread": ([set()] * 4 + [REAL] * 12 + [COMPLETE, REAL, COMPLETE]
                         + [CLASSICAL] * 4),
    "LengthTest": [REAL] * 4,
}


def check_reports(module, text):
    blocks = re.split(r"^(Closed under the global context|Axioms:)\n", text, flags=re.M)
    expected = ALLOWED[module]
    if blocks[0] or len(blocks) != 1 + 2 * len(expected):
        raise ValueError(f"{module}: missing or extra dependency report")
    for n, (header, body, names) in enumerate(zip(blocks[1::2], blocks[2::2], expected), 1):
        found = [line.split()[0].rstrip(":") for line in body.splitlines()
                 if line and not line[0].isspace()]
        if ((header == "Axioms:") != bool(names) or sorted(found) != sorted(names)
                or (not names and body)):
            raise ValueError(f"{module}: unexpected assumptions in proof {n}: {found}")


def coq():
    with tempfile.TemporaryDirectory(prefix="measure-") as tmp:
        for module, path in SOURCES.items():
            source = Path(tmp, module + ".v")
            source.write_bytes((ROOT / path).read_bytes())
            result = subprocess.run(["coqc", "-q", source.name], cwd=tmp, text=True,
                                    stdout=subprocess.PIPE, check=True)
            check_reports(module, result.stdout)
        subprocess.run(["coqchk", "-silent", *SOURCES], cwd=tmp, check=True)
    result = subprocess.run([sys.executable, "monograph/checks/ch19_worth_keeping.py"],
                            cwd=ROOT, text=True, stdout=subprocess.PIPE, check=True)
    if result.stdout.splitlines() != ["prices meeting the naming-free list: 3", "failures: 0 []"]:
        raise ValueError("The chapter 19 examples changed")


def dome():
    # The guarded axiom reports are part of the Lean sources. Re-elaborate
    # the final statements even if Lake already has compiled dependencies.
    subprocess.run(["lake", "build", "ThieleBook.DomeMotion"], cwd=LEAN, check=True,
                   stdout=sys.stderr)
    for module in ("DomeFlow", "DomeMotion"):
        subprocess.run(["lake", "env", "lean", f"ThieleBook/{module}.lean"],
                       cwd=LEAN, check=True, stdout=sys.stderr)


def replay():
    coq()
    dome()
    return ("L-71b", "L-114b", "L-84b", "X:thiele_machine_math_spec:spec:continuum")


if __name__ == "__main__":
    print(*replay(), sep="\n")
