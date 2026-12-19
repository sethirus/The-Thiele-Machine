"""Recompile the tree game's room thresholds as statements about the machine.

RootTreeRoom.v restates T20 and T21 on the machine of RootGraph.v: a run
that covers the root needs h + 2 places, h + 2 places suffice, and a run of
total price 0 covers it exactly when there are stock(h) places."""
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from research.frame import check_root_graph

HERE = check_root_graph.HERE
STATED = ("room_floor", "room_attained", "free_room")
KEY = "RootTreeRoom: %d results closed under the global context; coqchk passed."


def compile_named(tmp, coqc, name, source):
    (tmp / name).write_text(source)
    done = subprocess.run([*coqc, name], cwd=tmp, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return done.returncode, done.stdout


def prepare(tmp):
    """Compile the kernel, the game files, RootGraph.v and VisitRoom.v."""
    coqc = check_root_graph.prepare(tmp)
    for name in ("RootGraph.v", "VisitRoom.v"):
        shutil.copy(HERE / name, tmp)
        subprocess.run([*coqc, name], cwd=tmp, check=True, stdout=subprocess.DEVNULL)
    return coqc


def replay(tmp, coqc, source):
    if check_root_graph.asked(source) != STATED:
        raise RuntimeError(f"RootTreeRoom.v asks about: {check_root_graph.asked(source)}")
    for word in ("Axiom", "Admitted", "Parameter", "Hypothesis"):
        if word in source:
            raise RuntimeError("RootTreeRoom.v declares an assumption")
    code, report = compile_named(tmp, coqc, "RootTreeRoom.v", source)
    if code or report.splitlines() != ["Closed under the global context"] * len(STATED):
        raise RuntimeError(report)


def check(tmp):
    coqc = prepare(tmp)
    replay(tmp, coqc, (HERE / "RootTreeRoom.v").read_text())
    subprocess.run(["coqchk", "-silent", "-R", "kernel", "Kernel", "RootTreeRoom"],
                   cwd=tmp, check=True)
    print(KEY % len(STATED), flush=True)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="root-tree-room-") as directory:
        check(Path(directory))
    sys.exit(0)
