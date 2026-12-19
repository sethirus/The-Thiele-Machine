"""Recompile the register game as a Thiele machine.

Without arguments this replays RootMix.v against the book's game file.
With --five it also rebuilds the five-register time layers in the kernel
and replays RootMixFive.v, which takes much longer.  The layers are checked
by coqc with vm_compute, as in the five-register CI job.  coqchk has no
such evaluator and would redo that computation in the kernel's reducer:
here it ran seven hours and passed 19.9 GB without finishing, so --five
checks what each result assumes but does not run coqchk."""
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from research.frame import check_root

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
GAME = ROOT / "monograph/checks/ch22_mixexact.v"
FIVE = ROOT / "monograph/checks/certificates/plain_five_replay.v"
RESULTS = (
    "mix_member", "runs_are_machine_runs", "machine_runs_are_runs",
    "mix_keeping_costs", "mix_ceiling", "mix_attained", "keep_ceiling",
    "keep_attained", "keep_merges_by_the_root", "erase_merges",
    "free_move_undone", "free_keeps_apart", "mix_every_kept_reading_is_paid",
    "timed_runs_are_free_runs", "free_runs_are_timed",
    "first_arrival_is_the_shortest_free_run", "the_89_move_run",
)
FILES = {"RootMix.v": RESULTS, "RootMixFive.v": ("five_register_runs",)}
KEY = "RootMix: %d results closed under the global context; coqchk passed."
KEY_FIVE = ("RootMixFive: the five-register shortest runs closed under the global context; "
            "checked by coqc with vm_compute.")


def asked(source):
    return tuple(line.split()[2].rstrip(".") for line in source.splitlines()
                 if line.startswith("Print Assumptions "))


def prepare(tmp):
    """Compile the kernel, the root and the game file."""
    coqc = check_root.prepare(tmp)
    code, report = check_root.compile_root(tmp, coqc, (HERE / "Root.v").read_text())
    if code:
        raise RuntimeError(report)
    shutil.copy(GAME, tmp)
    subprocess.run(["coqc", "-q", GAME.name], cwd=tmp, check=True,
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
    replay(tmp, coqc, "RootMix.v")
    subprocess.run(["coqchk", "-silent", "-R", "kernel", "Kernel", "RootMix"],
                   cwd=tmp, check=True)
    print(KEY % len(RESULTS), flush=True)
    return coqc


def check_five(tmp):
    coqc = check(tmp)
    shutil.copy(FIVE, tmp)
    print("Compiling", FIVE.name, flush=True)
    subprocess.run(["coqc", "-q", FIVE.name], cwd=tmp, check=True,
                   stdout=subprocess.DEVNULL)
    replay(tmp, coqc, "RootMixFive.v")
    print(KEY_FIVE, flush=True)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="root-mix-") as directory:
        (check_five if "--five" in sys.argv[1:] else check)(Path(directory))
    sys.exit(0)
