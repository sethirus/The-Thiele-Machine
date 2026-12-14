"""One clean build for the deterministic runs in Chapters 1 to 3."""
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
KERNEL = ("UniversalCertificationCost", "CommitmentVsErasure", "PermanentCertification",
          "AxCore", "AxMerge", "AxThiele")
MINIMAL = ("CompleteHost", "SharpHost", "HeatOrRoom", "StepLaw", "HaltingHole")
SOURCES = {f"Kernel/{m}.v": f"coq/kernel/{d}/{m}.v"
           for d, modules in (("nfi", KERNEL[:3]), ("foundation", KERNEL[3:]))
           for m in modules}
SOURCES.update({f"Minimal/{m}.v": f"minimal/{m}.v" for m in MINIMAL})
SOURCES["Stopping.v"] = "research/frame/Stopping.v"
LOAD = ["-Q", "Kernel", "Kernel", "-Q", "Minimal", "Minimal"]
EXAMPLE = "monograph/checks/ch01_04.py"


def names(module, *items):
    return {module + "." + item for item in items}


def run(*items):
    return names("Stopping", *items)


ROWS = {
    "1": names("Kernel.AxThiele", "latch_is_thiele", "thiele_floor", "flat_is_not_thiele")
         | names("Kernel.AxCore", "ax_total_app", "ax_floor_iff_a2"),
    "2": run("stays", "no_outgoing"),
    "3": run("stays", "incoming", "follow", "toll_member", "membership"),
    "4": run("alternatives") | names("Minimal.StepLaw", "merge_is_collision",
        "first_revisit_start_or_merge", "revisit_periodic", "later_steps_repeat"),
    "5": run("no_outgoing", "incoming") | names("Minimal.HaltingHole",
        "partial_raises_without_merge", "totalised_halt_is_merge"),
    "6": run("no_lap", "fork", "counted", "deadline"),
    "7": run("hotel", "rooms", "missing")
         | names("Minimal.HeatOrRoom", "permanent_flip_iterates_distinct"),
    "8": run("chair_price"),
    "9": names("Minimal.CompleteHost", "held_prefix_capacity", "finite_hold_run_collision")
         | names("Minimal.SharpHost", "held_states_exact", "held_states_count",
                 "held_states_nodup", "entry_outside", "entry_enters", "held_closed",
                 "capacity_exact", "first_collision"),
    "10": run("period", "no_lap", "many", "append", "undo", "no_gain"),
    "11": run("next_price", "chair_price"),
    "11b": run("delay", "next_price", "local_price"),
    "12": run("chair_price"),
}
SPEC = {
    "spec:stop-slips": ROWS["5"] | ROWS["6"],
    "def:thiele": ROWS["1"], "def:toll": ROWS["1"],
    "spec:fresh": ROWS["4"] | ROWS["6"], "spec:step-law": ROWS["4"],
    "spec:keeping-run": ROWS["6"], "spec:stopped-reading": ROWS["3"],
    "spec:chairs": ROWS["8"], "spec:5a5b": ROWS["11b"],
    "spec:run-fresh": ROWS["6"], "spec:hotel": ROWS["7"],
    "spec:zermelo": ROWS["10"], "spec:all-perm": ROWS["10"],
    "spec:cut-strip": run("strip", "no_outgoing"), "spec:hold-off": ROWS["9"],
    "spec:toll-follows": ROWS["12"],
}
CLAIMS = {f"L-{k}": v for k, v in ROWS.items()}
CLAIMS.update({f"X:thiele_machine_math_spec:{k}": v for k, v in SPEC.items()})


def reports(directory):
    modules = [file[:-2].replace("/", ".") for file in SOURCES]
    wanted = sorted(set.union(*CLAIMS.values()))
    (directory / "Reports.v").write_text("Require " + " ".join(modules) + ".\n" +
        "".join(f"Print Assumptions {proof}.\n" for proof in wanted))
    result = subprocess.run(["coqc", "-q", *LOAD, "Reports.v"], cwd=directory,
                            check=True, text=True, stdout=subprocess.PIPE)
    if result.stdout.splitlines() != ["Closed under the global context"] * len(wanted):
        raise ValueError("Incomplete stopping proofs or open assumptions\n" + result.stdout)
    subprocess.run(["coqchk", "-silent", *LOAD, *modules], cwd=directory, check=True)
    examples = subprocess.run([sys.executable, str(ROOT / EXAMPLE)], cwd=directory,
                              check=True, text=True, stdout=subprocess.PIPE)
    if [s for s in examples.stdout.splitlines() if s.startswith("failures:")] != ["failures: 0"]:
        raise ValueError("Missing or failed deterministic examples")
    return [key for key, needed in CLAIMS.items() if needed and needed.issubset(wanted)]


def replay():
    with tempfile.TemporaryDirectory(prefix="stopping-") as tmp:
        room = Path(tmp)
        for file, source in SOURCES.items():
            (room / file).parent.mkdir(exist_ok=True)
            (room / file).write_bytes((ROOT / source).read_bytes())
            subprocess.run(["coqc", "-q", *LOAD, file], cwd=room, check=True,
                           stdout=subprocess.DEVNULL)
        return reports(room)


if __name__ == "__main__":
    print(*replay(), sep="\n")
