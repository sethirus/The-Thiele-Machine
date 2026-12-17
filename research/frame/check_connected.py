"""Check which headline theorems rest on the shared two-budget theorems.

Connected.lean follows the constants in each proof term and prints, for each
headline theorem, the shared theorems it reaches. This script compiles that
file after its imports and compares the report with connected.json. A theorem
listed under must_use has to reach the shared theorem. A theorem listed under
stands_alone must reach none. A headline in one file and absent from the other
is an error, so a new result has to be placed in one group or the other.
"""
import json
import os
import re
import sys
from pathlib import Path
from subprocess import PIPE, STDOUT, run
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LEAN = ROOT / "monograph/checks/lean"
KEY = "Headline theorems match the recorded use of the shared theorems."


def record():
    return json.loads((HERE / "connected.json").read_text(encoding="utf-8"))


def heads(text):
    """The headline names Connected.lean asks about."""
    block = re.search(r"def heads : List Name :=\s*\[(.*?)\]", text, re.S)
    if not block:
        raise ValueError("Connected.lean lists no headline theorems")
    return re.findall(r"`([A-Za-z0-9_.]+)", block.group(1))


def parse(report):
    found = {}
    for row in report.splitlines():
        match = re.fullmatch(r"([A-Za-z0-9_.]+): \[(.*)\]", row.strip())
        if not match:
            raise ValueError(f"Unexpected line in the report: {row!r}")
        if match.group(1) in found:
            raise ValueError(f"{match.group(1)} reported twice")
        found[match.group(1)] = [name for name in match.group(2).split(", ") if name]
    return found


def compare(data, found, asked):
    results = data["results"]
    if list(results) != asked or list(found) != asked:
        raise ValueError("The headline list, the record and the report name different theorems")
    for name in asked:
        if found[name] != results[name]:
            raise ValueError(f"{name} reaches {found[name]}; the record says {results[name]}")
    for shared, users in data["must_use"].items():
        for name in users:
            if shared not in results[name]:
                raise ValueError(f"{name} is recorded as using {shared} and does not reach it")
    for name in data["stands_alone"]:
        if results[name]:
            raise ValueError(f"{name} is recorded as standing alone and reaches {results[name]}")
    placed = {name for users in data["must_use"].values() for name in users} | set(data["stands_alone"])
    for name in asked:
        if "TwoBudgets.logarithmic" in results[name] and name not in placed:
            raise ValueError(f"{name} reaches the shared theorem and is not placed")


def order(name, found):
    """Local modules in the order they must be compiled."""
    path = HERE / (name.replace(".", "/") + ".lean")
    for row in path.read_text(encoding="utf-8").splitlines():
        if row.startswith("import "):
            module = row.split()[1]
            if (HERE / (module.replace(".", "/") + ".lean")).exists():
                order(module, found)
    if name not in found:
        found.append(name)
    return found


def lean():
    """Compile the imports of Connected.lean, then return what it prints."""
    modules = order("Connected", [])
    with TemporaryDirectory(prefix="connected-") as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        for module in modules:
            out = Path(tmp) / (module.replace(".", "/") + ".olean")
            out.parent.mkdir(parents=True, exist_ok=True)
            source = HERE / (module.replace(".", "/") + ".lean")
            result = run(["lake", "env", "lean", "--root", str(HERE), "-o", str(out), str(source)],
                         cwd=LEAN, env=env, stdout=PIPE, stderr=STDOUT, text=True)
            if result.returncode:
                raise RuntimeError(f"{module} did not compile:\n{result.stdout[-2000:]}")
    return result.stdout


def main(argv=None):
    data = record()
    asked = heads((HERE / "Connected.lean").read_text(encoding="utf-8"))
    if "--record" in (argv if argv is not None else sys.argv[1:]):
        compare(data, data["results"], asked)
        print("Record is consistent with the headline list. Lean was not run.")
        return 0
    compare(data, parse(lean()), asked)
    print(KEY)
    return 0


if __name__ == "__main__":
    sys.exit(main())
