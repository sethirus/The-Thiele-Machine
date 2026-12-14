"""Replay the formal Chapter 18 examples. The five field classifications are separate."""
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
SOURCES = {f"Kernel/{name}.v": f"coq/kernel/{group}/{name}.v"
           for group, names in (
               ("nfi", ("UniversalCertificationCost", "CommitmentVsErasure",
                        "PermanentCertification", "PermanentRecordPricing")),
               ("foundation", ("NecFThreeState",)),
               ("frontier", ("ObservationPolicy",)),
               ("reductions", ("TPMQuoteGap",)))
           for name in names}
WORLD = "ch18_claims_about_the_world"
SOURCES[WORLD + ".v"] = "monograph/checks/" + WORLD + ".v"
SOURCES["Desk.v"] = "research/frame/Desk.v"
EXAMPLE = "monograph/checks/ch18_five_systems.py"
YES = ("Kernel.PermanentRecordPricing.permanent_flip_merges_on_yes_side", "Desk.collision")
GAP = ("Kernel.TPMQuoteGap.quote_cannot_attest_unmeasured_state",
       "Kernel.ObservationPolicy.decoding_requires_fiber_constancy")
CLAIMS = {
    "L-66": YES,
    "L-67": GAP + tuple(WORLD + "." + name for name in (
        "the_machine_sees_the_world_only_through_the_sensor",
        "a_world_claim_is_established_only_through_the_sensor",
        "a_sensor_that_leaves_the_claim_open_defeats_the_record",
        "the_record_establishes_claims_about_the_machine_s_own_state",
        "raising_only_on_a_passing_check_is_established", "the_stored_reading_is_established",
        "the_world_can_change_between_the_check_and_the_commit",
        "the_oven_is_established_exactly_under_the_assumption_about_the_sensor")),
    "X:thiele_machine_math_spec:spec:yes-side": YES,
    "X:thiele_machine_math_spec:spec:quote": GAP + ("Desk.same", "Desk.missed", "Desk.vacuous"),
    "X:thiele_machine_math_spec:spec:schedule": ("Desk.schedule",),
    "X:thiele_machine_math_spec:spec:merkle": ("Desk.brackets",),
}
FLAGS = ["-Q", "Kernel", "Kernel"]


def verify(output, expected, examples):
    if not expected or output.splitlines() != ["Closed under the global context"] * len(expected):
        raise ValueError("Incomplete or open Chapter 18 proofs")
    if examples.splitlines() != ["casper forks checked: 16384 + 158", "failures: 0 []"]:
        raise ValueError("Missing or failed Chapter 18 examples")


def reports(room):
    modules = [file[:-2].replace("/", ".") for file in SOURCES]
    names = sorted({name for group in CLAIMS.values() for name in group})
    (room / "Reports.v").write_text("Require " + " ".join(modules) + ".\n" +
                                    "".join(f"Print Assumptions {n}.\n" for n in names))
    output = subprocess.check_output(["coqc", "-q", *FLAGS, "Reports.v"], cwd=room, text=True)
    subprocess.run(["coqchk", "-silent", *FLAGS, *modules], cwd=room, check=True)
    examples = subprocess.check_output([sys.executable, str(ROOT / EXAMPLE)], cwd=room, text=True)
    verify(output, names, examples)
    return [key for key, proofs in CLAIMS.items() if proofs and set(proofs) <= set(names)]


def replay():
    with tempfile.TemporaryDirectory(prefix="desk-") as tmp:
        room = Path(tmp)
        (room / "Kernel").mkdir()
        for file, source in SOURCES.items():
            (room / file).write_bytes((ROOT / source).read_bytes())
            subprocess.run(["coqc", "-q", *FLAGS, file], cwd=room, check=True,
                           stdout=subprocess.DEVNULL)
        return reports(room)


if __name__ == "__main__":
    print(*replay(), sep="\n")
