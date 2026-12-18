"""Recompile the graph game and the tree game as Thiele machines.

Without arguments this replays RootGraph.v and RootTree.v against the book's
game files.  With --all it also rebuilds the tree price proofs through
stem/Jump.v and replays RootTreeAll.v, which takes much longer."""
from pathlib import Path
import resource
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from research.frame import check_root, check_root_strip

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TREE = ROOT / "research/uncomputation/decomposition"
GRAPH = (
    "graph_member", "gplays_are_runs", "gruns_are_plays", "gsettling_costs",
    "floor_transfers", "settle_floor_transfers", "settle_run",
    "gcommit_merges_by_the_root", "gwipe_merges", "run_good",
    "gfree_keeps_apart", "gevery_kept_reading_is_paid",
)
TREES = (
    "tree_loop_free", "tree_member", "tree_reach_run", "tree_reach_floor",
    "tree_reach_exact", "tree_settle_run", "tree_settle_floor",
    "tree_floor_at", "tree_exact_at", "tree_kept_reading_is_paid",
)
ALL = ("tree_run_prices",)
FILES = {"RootGraph.v": GRAPH, "RootTree.v": TREES, "RootTreeAll.v": ALL}
# The files stem/Jump.v needs, in the order check_tree.py compiles them.
STEM = (
    "stem/StemBoard.v", "Upper.v", "stem/Checks.v", "stem/Projection.v",
    "stem/StemProof.v", "stem/Cut.v", "stem/Track.v", "stem/Bridge.v",
    "stem/Layout.v", "stem/FirstJump.v", "stem/Residue.v", "stem/Retained.v",
    "stem/Mixed.v", "stem/Anchor.v", "stem/Release.v", "stem/Signals.v",
    "stem/Five.v", "stem/Second.v", "stem/LongLayout.v", "stem/LongBoard.v",
    "stem/Shared.v", "Two.v", "stem/Double.v", "stem/StepProof.v",
    "stem/Jump.v",
)
KEY = "RootGraph: %d results closed under the global context; coqchk passed."
KEY_ALL = "RootTreeAll: tree run prices closed under the global context through height 133; coqchk passed."


def asked(source):
    return tuple(line.split()[2].rstrip(".") for line in source.splitlines()
                 if line.startswith("Print Assumptions "))


def prepare(tmp):
    """Compile the kernel, the root, the game files and the two tree files."""
    coqc = check_root_strip.prepare(tmp)
    for name in ("TreeHome.v", "TreePrices.v"):
        shutil.copy(TREE / name, tmp)
        subprocess.run(["coqc", "-q", name], cwd=tmp, check=True,
                       stdout=subprocess.DEVNULL)
    return coqc


def compile_file(tmp, coqc, name, text):
    (tmp / name).write_text(text)
    done = subprocess.run([*coqc, name], cwd=tmp, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return done.returncode, done.stdout


def replay(tmp, coqc, name):
    source = (HERE / name).read_text()
    if asked(source) != FILES[name]:
        raise RuntimeError(f"{name} asks about: {asked(source)}")
    for word in ("Axiom", "Admitted", "Parameter", "Hypothesis"):
        if word in source:
            raise RuntimeError(f"{name} declares an assumption")
    code, report = compile_file(tmp, coqc, name, source)
    if code or report.splitlines() != ["Closed under the global context"] * len(FILES[name]):
        raise RuntimeError(report)


def check(tmp):
    coqc = prepare(tmp)
    replay(tmp, coqc, "RootGraph.v")
    replay(tmp, coqc, "RootTree.v")
    subprocess.run(["coqchk", "-silent", "-R", "kernel", "Kernel", "RootGraph", "RootTree"],
                   cwd=tmp, check=True)
    print(KEY % (len(GRAPH) + len(TREES)), flush=True)
    return coqc


def build_stem(tmp):
    """Generate and compile the tree price proofs up to stem/Jump.v."""
    sys.path.insert(0, str(TREE))
    from stem.diagram import LONG_TABLE, generate
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    stack = 64 * 1024 * 1024
    if soft != resource.RLIM_INFINITY and soft < stack:
        if hard != resource.RLIM_INFINITY and hard < stack:
            raise RuntimeError("the tree replay needs a stack limit of at least 64 MiB")
        resource.setrlimit(resource.RLIMIT_STACK, (stack, hard))
    generate(tmp / "Upper.v")
    generate(tmp / "Two.v", LONG_TABLE, long=True)
    for name in STEM:
        if "/" in name:
            shutil.copy(TREE / name, tmp)
        print("Compiling", Path(name).name, flush=True)
        subprocess.run(["coqc", "-q", Path(name).name], cwd=tmp, check=True,
                       stdout=subprocess.DEVNULL)


def check_all(tmp):
    coqc = check(tmp)
    build_stem(tmp)
    replay(tmp, coqc, "RootTreeAll.v")
    subprocess.run(["coqchk", "-bytecode-compiler", "yes", "-silent",
                    "-R", "kernel", "Kernel", "RootTreeAll"], cwd=tmp, check=True)
    print(KEY_ALL, flush=True)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="root-graph-") as directory:
        (check_all if "--all" in sys.argv[1:] else check)(Path(directory))
    sys.exit(0)
