"""Record which results about the game machines rest on the base and which do not.

The strip, the tree and the registers are each built as a machine in Coq.
This check follows the constants in the proof of each result with
Print All Dependencies and compares what it reaches with rooted.json.

A result listed under "base" has to reach the machine's definition or a
part of the root theorem. A result listed under "own" is a size: a wall, a
floor or a ceiling. It has to reach the game's own counting theorem and
neither the definition nor the root. The check fails when a result changes
side, so a size cannot be reported as following from the base.
"""
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import check_root_graph, check_root_mix
else:
    import check_root_graph
    import check_root_mix

HERE = Path(__file__).resolve().parent
KEY = "The membership and merge results reach the base; the walls, floors and ceilings reach only their game's counting."
FILES = ("RootStrip.v", "RootGraph.v", "RootTree.v", "RootMix.v")


def record():
    return json.loads((HERE / "rooted.json").read_text(encoding="utf-8"))


def judge(data, found):
    """Compare what each result reaches with the record and with its side."""
    base, own = data["base"], data["own"]
    if set(base) & set(own):
        raise ValueError("A result is listed on both sides")
    if list(found) != [*base, *own]:
        raise ValueError("The report and the record name different results")
    core = [*data["definition"], *data["root"]]
    for name, reached in found.items():
        recorded = base.get(name, own.get(name))
        if reached != recorded:
            raise ValueError(f"{name} reaches {reached}; the record says {recorded}")
        on_base = any(mark in reached for mark in core)
        if name in base and not on_base:
            raise ValueError(f"{name} is listed under the base and reaches none of it")
        if name in own and on_base:
            raise ValueError(f"{name} is listed as the game's own counting and reaches the base")
        if name in own and not any(mark in reached for mark in data["counting"]):
            raise ValueError(f"{name} reaches no counting theorem of its game")


def names(listing):
    """The constants a Print All Dependencies listing names."""
    return set(re.findall(r"^([A-Za-z_][A-Za-z0-9_.']*) :", listing, re.M))


def marks(data, listing):
    found = names(listing)
    return [mark for mark in [*data["definition"], *data["root"], *data["counting"]]
            if any(name == mark or name.startswith(mark + ".") for name in found)]


def prepare(tmp):
    """Compile the root and the three game machines."""
    coqc = check_root_graph.prepare(tmp)
    shutil.copy(check_root_mix.GAME, tmp)
    subprocess.run(["coqc", "-q", check_root_mix.GAME.name], cwd=tmp, check=True,
                   stdout=subprocess.DEVNULL)
    for name in FILES:
        shutil.copy(HERE / name, tmp)
        subprocess.run([*coqc, name], cwd=tmp, check=True, stdout=subprocess.DEVNULL)
    return coqc


def listing(tmp, coqc, head):
    modules = " ".join(name[:-2] for name in FILES)
    (tmp / "RootedProbe.v").write_text(f"Require {modules}.\nPrint All Dependencies {head}.\n")
    done = subprocess.run([*coqc, "RootedProbe.v"], cwd=tmp, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if done.returncode:
        raise RuntimeError(done.stdout)
    return done.stdout


def report(data, tmp):
    coqc = prepare(tmp)
    return {head: marks(data, listing(tmp, coqc, head)) for head in [*data["base"], *data["own"]]}


def main(argv=None):
    args = argv if argv is not None else sys.argv[1:]
    data = record()
    if "--record" in args:
        judge(data, {**data["base"], **data["own"]})
        print("The record is consistent. Coq was not run.")
        return 0
    with TemporaryDirectory(prefix="rooted-coq-") as directory:
        judge(data, report(data, Path(directory)))
    print(KEY)
    return 0


if __name__ == "__main__":
    sys.exit(main())
