"""Recheck the shortcut, decision and signed-page arguments from sources."""
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
SOURCES = {
    "UniversalCertificationCost": "coq/kernel/nfi/UniversalCertificationCost.v",
    "Judge": "research/frame/Judge.v",
    "Fees": "monograph/checks/ch18_fees_and_walls.v",
    "Evidence": "monograph/checks/ch18_evidence_cost.v",
}
EXAMPLE = "monograph/checks/ch17_diagonal.py"
SPEC = "X:thiele_machine_math_spec:"
DIAGONAL = ("Judge.mismatch", "Judge.no_judge")
CLAIMS = {
    SPEC + "spec:other-doors": ("Judge.reset_rounds", "Judge.both_merge", "Judge.one_bit"),
    SPEC + "spec:no-new-computation": ("Judge.answers", "Judge.saved_steps"),
    "L-60": DIAGONAL,
    SPEC + "spec:no-autopilot": DIAGONAL,
    SPEC + "remark-after-spec:no-autopilot": (*DIAGONAL, "Judge.two_cards"),
    SPEC + "spec:not-unknowable": (*DIAGONAL, "Judge.one_card", "Judge.choose_person"),
    SPEC + "remark-after-spec:grounded": (*DIAGONAL, "Judge.hat"),
    "L-60b": ("Fees.fee_clash", "Evidence.paid_at_walk", "Evidence.cost_is_per_reader",
              "Evidence.equivocation_costs_no_more_than_both_honest_runs"),
    "L-60c": ("Evidence.equivocation_leaves_evidence", "Evidence.a_key_alone_can_equivocate",
              "Fees.unreset_counter_cannot_equivocate", "Fees.one_reset_lets_it_equivocate"),
}


def verify(reports, names, examples):
    if not names or reports.splitlines() != ["Closed under the global context"] * len(names):
        raise ValueError("Unexpected or incomplete Coq assumption reports")
    if examples.splitlines() != ["failures: 0"]:
        raise ValueError("Diagonal examples failed")
    return [key for key, needed in CLAIMS.items() if needed and set(needed) <= set(names)]


def replay():
    with tempfile.TemporaryDirectory(prefix="judge-") as tmp:
        room = Path(tmp)
        for module, path in SOURCES.items():
            file = room / (module + ".v")
            file.write_bytes((ROOT / path).read_bytes())
            subprocess.run(["coqc", "-q", file.name], cwd=room, check=True,
                           stdout=subprocess.DEVNULL)
        names = sorted({name for group in CLAIMS.values() for name in group})
        (room / "Reports.v").write_text(
            "Require " + " ".join(SOURCES) + ".\n" +
            "".join(f"Print Assumptions {name}.\n" for name in names))
        output = subprocess.check_output(["coqc", "-q", "Reports.v"], cwd=room, text=True)
        subprocess.run(["coqchk", "-silent", *SOURCES], cwd=room, check=True)
        examples = subprocess.check_output([sys.executable, str(ROOT / EXAMPLE)], cwd=room, text=True)
        return verify(output, names, examples)


if __name__ == "__main__":
    print(*replay(), sep="\n")
