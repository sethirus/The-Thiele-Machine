"""Replay the box and cup arguments, including instruction-dependent events."""
from pathlib import Path
import subprocess
import tempfile
import sys

ROOT = Path(__file__).resolve().parents[2]
LOAD = ["-Q", "Kernel", "Kernel"]
SOURCES = {f"Kernel/{name}.v": f"coq/kernel/{folder}/{name}.v" for folder, files in (
    ("foundation", ("StructuralCore", "StructuralCoreCover", "StructuralCoreAnyBase",
                    "StructuralRecordAxis",)),
    ("nfi", ("UniversalCertificationCost", "CommitmentVsErasure", "PermanentCertification")),
    ("foundation", ("RecordAxisDiscrimination", "AxCore", "AxMerge", "AxThiele", "Surcharge",
                    "ProbabilisticRecordCore", "ProbabilisticRecord")),
) for name in files}
SOURCES["MoveCups.v"] = "research/frame/MoveCups.v"
EXAMPLES = ["monograph/checks/ch14_box.py"]


def moves(names):
    return {"MoveCups." + name for name in names.split()}


def kernel(module, names):
    return {"Kernel." + module + "." + name for name in names.split()}


BOX = moves("factor whole_run must_reach cup_box")
CLEAN = moves("clean start_matters")
PRICE = moves("surcharge forget_more choose_event cup_box")
CHANCE = moves("random_boxes chances") | kernel(
    "ProbabilisticRecord", "fair_branch_honest biased_branch_honest branch_kernels_same_support "
    "schedule_determines_probabilities_refuted")
ROWS = {
    "48": BOX | CLEAN,
    "49": PRICE | CHANCE | kernel(
        "Surcharge", "ax_surcharge_is_thiele ax_surcharge_total ax_reprice_run ax_reprice_is_thiele"),
}
SPEC = {
    "box-is-cup": BOX,
    "clean-start": CLEAN | BOX,
    "toggle-timestamp": moves("hidden_clock in_step") | kernel(
        "StructuralRecordAxis", "toggle_computation_driven toggle_not_permanent toggle_not_latch"),
    "history-cup": moves("no_merge grows no_return") | kernel(
        "RecordAxisDiscrimination", "finite_reversible_cannot_write"),
    "free-choices": PRICE,
    "random-box": CHANCE,
}
CLAIMS = {f"L-{k}": v for k, v in ROWS.items()}
CLAIMS.update({f"X:thiele_machine_math_spec:spec:{k}": v for k, v in SPEC.items()})
CLAIMS["X:thiele_machine_math_spec:a-cup-and-a-die"] = moves(
    "die_reachable die_after_one cup_box clean whole_run")


def compile_sources(room):
    (room / "Kernel").mkdir()
    for file, source in SOURCES.items():
        (room / file).write_bytes((ROOT / source).read_bytes())
        subprocess.run(["coqc", "-q", *LOAD, file], cwd=room,
                       check=True, stdout=subprocess.DEVNULL)


def reports(room):
    modules = [file[:-2].replace("/", ".") for file in SOURCES]
    names = sorted(set.union(*CLAIMS.values()))
    (room / "Reports.v").write_text(
        "Require " + " ".join(modules) + ".\n"
        + "".join(f"Print Assumptions {name}.\n" for name in names))
    result = subprocess.run(["coqc", "-q", *LOAD, "Reports.v"], cwd=room, text=True,
                            check=True, stdout=subprocess.PIPE)
    if result.stdout.splitlines() != ["Closed under the global context"] * len(names):
        raise ValueError("Unverified cup result\n" + result.stdout)
    subprocess.run(["coqchk", "-silent", *LOAD, *modules], cwd=room, check=True)
    for script in EXAMPLES:
        out = subprocess.run([sys.executable, str(ROOT / script)], cwd=room,
                             text=True, check=True, stdout=subprocess.PIPE)
        if [line for line in out.stdout.splitlines() if line.startswith("failures:")] != ["failures: 0"]:
            raise ValueError(f"Example failure or absent summary in {script}")
    return [key for key, required in CLAIMS.items() if required and required.issubset(names)]


def replay():
    with tempfile.TemporaryDirectory(prefix="cups-") as tmp:
        room = Path(tmp)
        compile_sources(room)
        return reports(room)


if __name__ == "__main__":
    print(*replay(), sep="\n")
