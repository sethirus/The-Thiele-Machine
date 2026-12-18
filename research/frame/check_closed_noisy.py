"""Replay ClosedNoisy.v: the closed world, with and without noise, is one theorem.

A move that loses nothing gives a table of chances that keeps the even
spread, so the first result of Closed.v follows from the noisy theorem
of the spec (ThesisConsequences.v).  A table of chances gives a linear,
positive, unital map on diagonal inputs, so the noisy theorem on a
finite set follows from the quantum one (QuantumVisits.v).
"""

import re
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LOAD = ["-Q", "Kernel", "Kernel"]
KERNEL = [f"coq/kernel/nfi/{name}.v" for name in (
    "UniversalCertificationCost", "CommitmentVsErasure", "PermanentCertification",
    "PermanentRecordPricing", "PermanentCertificationEntropy", "PricingOnePremise")]
KERNEL += [f"coq/kernel/foundation/{name}.v" for name in ("AxCore", "AxMerge", "AxThiele")]
FILES = ["research/frame/HeatChecks.v", "research/frame/NoisyVisits.v",
         "research/frame/QuantumVisits.v", "monograph/checks/ch20_heat_floor_proof.v",
         "research/frame/ThesisConsequences.v"]

# What Coq 8.18 reports. Every name is an axiom of the Coq standard library
# that the cited noisy and quantum theorems already use.
REALS = {"ClassicalDedekindReals.sig_forall_dec",
         "FunctionalExtensionality.functional_extensionality_dep"}
CHOSEN = REALS | {"Description.constructive_definite_description", "Classical_Prop.classic"}
RESULTS = {
    "a_lossless_move_is_a_step": REALS,
    "a_lossless_move_keeps_even": REALS,
    "a_lossless_move_cannot_raise": CHOSEN,
    "the_closed_world_through_noise": CHOSEN,
    "a_table_is_a_diagonal_channel": CHOSEN,
}
CITED = ("entry_needs_infinite_yes", "positive_unital_no_entry")
STATED = (
    "Definition table (i : I) (s t : St) : R := if eq_dec (step s i) t then 1 else 0.",
    "  ax_step_injective X i -> keeps_even (table i).",
    "  ax_grows (X:=X) -> ax_step_injective X i -> ~ ax_exits s i.",
    "  ax_grows (X:=X) -> (forall i, ax_step_injective X i) -> ~ ax_distinction X starts.",
    "  (cols : forall j, rsum (Y ++ N) (fun i => T i j) = 1)\n"
    "  (closed : forall i j, In i Y -> In j N -> T i j = 0) :\n"
    "  forall o y, In o N -> In y Y -> T o y = 0.",
)
BANNED = r"\b(Admitted|admit|Axiom|Axioms|Parameter|Parameters|Conjecture|Abort|Hypothesis)\b"
KEY = "ClosedNoisy: %d results replay with the standard library's axioms only; coqchk passed."


def source():
    return (HERE / "ClosedNoisy.v").read_text(encoding="utf-8")


def stated(text):
    asked = tuple(line.split()[2].rstrip(".") for line in text.splitlines()
                  if line.startswith("Print Assumptions "))
    if asked != tuple(RESULTS):
        raise RuntimeError(f"results asked about: {asked}")
    code = re.sub(r"\(\*.*?\*\)", "", text, flags=re.S)
    found = re.search(BANNED, code)
    if found:
        raise RuntimeError(f"the source declares an assumption: {found.group(0)}")
    for piece in STATED + CITED:
        if piece not in text:
            raise RuntimeError(f"statement changed: {piece}")


def prepare(tmp):
    (tmp / "Kernel").mkdir()
    for path in KERNEL:
        target = tmp / "Kernel" / Path(path).name
        target.write_bytes((ROOT / path).read_bytes())
        subprocess.run(["coqc", "-q", *LOAD, f"Kernel/{target.name}"], cwd=tmp,
                       check=True, stdout=subprocess.DEVNULL)
    for path in FILES:
        (tmp / Path(path).name).write_bytes((ROOT / path).read_bytes())
        subprocess.run(["coqc", "-q", *LOAD, Path(path).name], cwd=tmp,
                       check=True, stdout=subprocess.DEVNULL)


def compile_text(tmp, text):
    (tmp / "ClosedNoisy.v").write_text(text, encoding="utf-8")
    done = subprocess.run(["coqc", "-q", *LOAD, "ClosedNoisy.v"], cwd=tmp, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return done.returncode, done.stdout


def verify(output):
    blocks = re.split(r"(?m)^(?=Closed under the global context$|Axioms:$)", output)
    if blocks[0] or len(blocks) - 1 != len(RESULTS):
        raise RuntimeError("missing or unexpected Coq report:\n" + output[-2000:])
    for (name, expected), block in zip(RESULTS.items(), blocks[1:], strict=True):
        found = set() if block.startswith("Closed") else {
            line.split()[0].rstrip(":") for line in block.splitlines()[1:]
            if line and not line[0].isspace()}
        if found != expected:
            raise RuntimeError(f"changed assumptions in {name}: {sorted(found)}")


def check(tmp):
    text = source()
    stated(text)
    prepare(tmp)
    code, report = compile_text(tmp, text)
    if code:
        raise RuntimeError(report)
    verify(report)
    subprocess.run(["coqchk", "-silent", *LOAD, "-R", ".", "", "ClosedNoisy"],
                   cwd=tmp, check=True)
    print(KEY % len(RESULTS), flush=True)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="closed-noisy-") as directory:
        check(Path(directory))
    sys.exit(0)
