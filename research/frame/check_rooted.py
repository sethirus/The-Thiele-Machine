"""Check which laws rest on the machine's definition and on the root theorem.

Each model built as a machine has one law. This check follows the constants
in the proof of each law and of each of its parts, in Lean through
Rooted.lean and in Coq through Print All Dependencies, and compares what
they reach with rooted.json.

A law has to reach the definition of a member and a part of the root. The
parts that are a model's own counting are recorded as reaching neither. One
theorem on each side is planted: a bound on the machine's runs proved with
no membership and no part of the root. The check has to reject it as a law.
"""
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import check_connected, check_root_graph, check_root_mix
else:
    import check_connected
    import check_root_graph
    import check_root_mix

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LEAN = ROOT / "monograph/checks/lean"
KEY = "Every law reaches the machine's definition and the root; the planted theorems are rejected."
COQ_MARKS = (
    "AxThiele.ax_thiele", "AxCore.ax_a2", "AxCore.ax_grows", "AxThiele.ax_distinction",
    "Root.raise_merges", "Root.no_return", "Root.toll_on_the_merge", "Root.room_for_turns",
    "ch22_toll.reach_wall", "ch22_settle.settle_ceiling", "ch22_toll.LastPennyFloor",
    "ch22_mixexact.whole_answers_are_inside_the_reach",
)
COQ_HEADS = (
    "RootLaws.strip_law", "RootLaws.tree_law", "RootLaws.mix_law",
    "RootStrip.strip_member", "RootStrip.commit_merges_by_the_root",
    "RootStrip.every_kept_reading_is_paid", "RootStrip.reach_ceiling", "RootStrip.strip_ceiling",
    "RootTree.tree_member", "RootGraph.gcommit_merges_by_the_root",
    "RootTree.tree_kept_reading_is_paid", "RootTree.tree_reach_floor",
    "RootTree.tree_settle_floor",
    "RootMix.mix_member", "RootMix.keep_merges_by_the_root",
    "RootMix.mix_every_kept_reading_is_paid", "RootMix.mix_ceiling", "RootMix.keep_ceiling",
    "RootLaws.planted",
)
LAW_FILES = ("RootStrip.v", "RootGraph.v", "RootTree.v", "RootMix.v")


def record():
    return json.loads((HERE / "rooted.json").read_text(encoding="utf-8"))


def lean_heads():
    return check_connected.heads((HERE / "Rooted.lean").read_text(encoding="utf-8"))


def accept(data, side, name, reached):
    """A law has to reach every part of the definition named and a part of the root."""
    for mark in data["definition"][side]:
        if mark not in reached:
            raise ValueError(f"{name} does not reach {mark}")
    if not any(mark in reached for mark in data["root"][side]):
        raise ValueError(f"{name} reaches no part of the root")


def compare(data, side, found, asked):
    results = data["results"][side]
    if list(results) != list(asked) or list(found) != list(asked):
        raise ValueError(f"The {side} headline list, the record and the report name different theorems")
    for name in asked:
        if found[name] != results[name]:
            raise ValueError(f"{name} reaches {found[name]}; the record says {results[name]}")
    laws, planted = data["laws"][side], data["planted"][side]
    if planted in laws:
        raise ValueError(f"{planted} is planted and is listed as a law")
    for name in laws:
        accept(data, side, name, results[name])
    try:
        accept(data, side, planted, results[planted])
    except ValueError:
        return
    raise ValueError(f"The planted theorem {planted} was accepted as a law")


def lean_report():
    """Compile the imports of Rooted.lean, then return what it prints."""
    modules = check_connected.order("Rooted", [])
    with TemporaryDirectory(prefix="rooted-") as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        for module in modules:
            out = Path(tmp) / (module.replace(".", "/") + ".olean")
            out.parent.mkdir(parents=True, exist_ok=True)
            source = HERE / (module.replace(".", "/") + ".lean")
            done = subprocess.run(
                ["lake", "env", "lean", "--root", str(HERE), "-o", str(out), str(source)],
                cwd=LEAN, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            if done.returncode:
                raise RuntimeError(f"{module} did not compile:\n{done.stdout[-2000:]}")
    return done.stdout


def names(listing):
    """The constants a Print All Dependencies listing names."""
    return set(re.findall(r"^([A-Za-z_][A-Za-z0-9_.']*) :", listing, re.M))


def marks(listing):
    found = names(listing)
    return [mark for mark in COQ_MARKS
            if any(name == mark or name.startswith(mark + ".") for name in found)]


def coq_prepare(tmp):
    """Compile the root, the three game machines and their laws."""
    coqc = check_root_graph.prepare(tmp)
    shutil.copy(check_root_mix.GAME, tmp)
    subprocess.run(["coqc", "-q", check_root_mix.GAME.name], cwd=tmp, check=True,
                   stdout=subprocess.DEVNULL)
    for name in LAW_FILES:
        shutil.copy(HERE / name, tmp)
        subprocess.run([*coqc, name], cwd=tmp, check=True, stdout=subprocess.DEVNULL)
    source = (HERE / "RootLaws.v").read_text()
    for word in ("Axiom", "Admitted", "Parameter", "Hypothesis"):
        if word in source:
            raise RuntimeError("RootLaws.v declares an assumption")
    (tmp / "RootLaws.v").write_text(source)
    done = subprocess.run([*coqc, "RootLaws.v"], cwd=tmp, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if done.returncode or done.stdout != (HERE / "root_laws.txt").read_text():
        raise RuntimeError(f"RootLaws.v does not print the recorded statements:\n{done.stdout}")
    subprocess.run(["coqchk", "-silent", "-R", "kernel", "Kernel", "RootLaws"],
                   cwd=tmp, check=True)
    return coqc


def coq_listing(tmp, coqc, head):
    (tmp / "RootedProbe.v").write_text(f"Require RootLaws.\nPrint All Dependencies {head}.\n")
    done = subprocess.run([*coqc, "RootedProbe.v"], cwd=tmp, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if done.returncode:
        raise RuntimeError(done.stdout)
    return done.stdout


def coq_report(tmp):
    coqc = coq_prepare(tmp)
    return {head: marks(coq_listing(tmp, coqc, head)) for head in COQ_HEADS}


def main(argv=None):
    args = argv if argv is not None else sys.argv[1:]
    data = record()
    if "--record" in args:
        compare(data, "lean", data["results"]["lean"], lean_heads())
        compare(data, "coq", data["results"]["coq"], COQ_HEADS)
        print("Record is consistent with the headline lists. Neither prover was run.")
        return 0
    if "--lean" in args or "--coq" not in args:
        compare(data, "lean", check_connected.parse(lean_report()), lean_heads())
        print("Lean: the laws reach the machine's definition and the root.", flush=True)
    if "--coq" in args or "--lean" not in args:
        with TemporaryDirectory(prefix="rooted-coq-") as directory:
            compare(data, "coq", coq_report(Path(directory)), COQ_HEADS)
        print("Coq: the laws reach the machine's definition and the root.", flush=True)
    if "--lean" not in args and "--coq" not in args:
        print(KEY)
    return 0


if __name__ == "__main__":
    sys.exit(main())
