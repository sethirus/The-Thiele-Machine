"""Replay the deductions of the remark "What follows from it".

ThesisConsequences.v and ThesisConsequences.lean prove each deduction of
the remark from the proposition it cites. This script compiles both after
their imports, prints what every theorem assumes, and compares that with the
lists below. It also checks that every clause of the remark, as numbered in
the collapse-models record, is given a theorem or a stated reason.
"""
import json
import os
import re
import subprocess
import sys
import tempfile
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.append(str(HERE))
from lean_output import lean_run  # noqa: E402
LEAN = ROOT / "monograph/checks/lean"
KEY = "X:thiele_machine_math_spec:spec:thesis-consequences"
RECORD = ROOT / "research/papers/reviews/collapse_models/passages.json"
COQ_FILE = HERE / "ThesisConsequences.v"
LEAN_FILE = HERE / "ThesisConsequences.lean"

# Coq files in the order they compile. The last is the file under test.
LOAD = ["-Q", "Kernel", "Kernel"]
SOURCES = {f"Kernel/{name}.v": f"coq/kernel/nfi/{name}.v" for name in (
    "UniversalCertificationCost", "CommitmentVsErasure", "PermanentCertification",
    "PermanentRecordPricing", "PermanentCertificationEntropy", "PricingOnePremise")}
SOURCES.update({
    "HeatChecks.v": "research/frame/HeatChecks.v",
    "NoisyVisits.v": "research/frame/NoisyVisits.v",
    "QuantumVisits.v": "research/frame/QuantumVisits.v",
    "ch20_heat_floor_proof.v": "monograph/checks/ch20_heat_floor_proof.v",
})
LEAN_IMPORTS = ("Cooling", "Spread")

# What Coq 8.18 reports for each theorem. Every name is an axiom of the Coq
# standard library: the real numbers, function extensionality, excluded
# middle and definite description. The cited theorems use the same ones.
REALS = {"ClassicalDedekindReals.sig_forall_dec",
         "FunctionalExtensionality.functional_extensionality_dep",
         "Classical_Prop.classic"}
CHOSEN = REALS | {"Description.constructive_definite_description"}
SIGNED = REALS | {"ClassicalDedekindReals.sig_not_dec"}
COQ = {
    "finite_product": set(),
    "entry_needs_infinite_yes": CHOSEN,
    "entry_needs_infinite_whole": CHOSEN,
    "fixed_carrier_infinite_outside": CHOSEN,
    "concentrating_contradicts_thesis": SIGNED,
    "permanent_subspace_no_entry": CHOSEN,
    "permanent_entry_rules_out_finite": CHOSEN,
    "shift_outside_of_dimension_one": CHOSEN,
    "bath_room_costs_heat": SIGNED,
}
LEAN_NAMES = ("tensor_finite", "outside_infinite_dimensional", "outside_finishes",
              "even_mixture_test", "even_mixture_rate", "convergence_suffices",
              "fixing_passes", "normal_jumps_pass", "equal_energies",
              "preferred_temperature_alone", "two_level_rates")
LEAN_AXIOMS = "propext, Classical.choice, Quot.sound"

# The proved result each theorem calls. The name has to occur in the file.
CITED = {
    "entry_needs_infinite_yes": "closed_finite",
    "concentrating_contradicts_thesis": "even_step",
    "permanent_subspace_no_entry": "channel_support",
    "shift_outside_of_dimension_one": "ladder_entry",
    "bath_room_costs_heat": "HeatFloorProof.heat_floor_doubly_stochastic",
    "outside_finishes": "Spread.outside",
    "convergence_suffices": "Cooling.limit",
    "fixing_passes": "Cooling.limit",
    "normal_jumps_pass": "Cooling.normal",
    "two_level_rates": "Cooling.imbalance",
    "tensor_finite": "Module.finrank_tensorProduct",
}

# Every clause of the remark. A clause has theorems, or a reason, or both.
CLAUSES = {
    "r0": {"reason": "The kind line. It names a citation, which is a matter for the "
                     "source review in research/papers/reviews/collapse_models."},
    "r1": {"reason": "The hypothesis. It is the premise keeps_even for a table, unital "
                     "for a map on operators, and F 1 = 1 in the Lean file."},
    "r2": {"theorems": ["entry_needs_infinite_yes", "entry_needs_infinite_whole"]},
    "r3": {"theorems": ["permanent_subspace_no_entry", "permanent_entry_rules_out_finite"]},
    "r4": {"theorems": ["finite_product", "fixed_carrier_infinite_outside",
                        "tensor_finite", "outside_infinite_dimensional"]},
    "r5": {"reason": "It announces the example of the next sentence and claims nothing "
                     "further."},
    "r6": {"theorems": ["shift_outside_of_dimension_one"]},
    "r7": {"theorems": ["outside_finishes"]},
    "r8": {"theorems": ["bath_room_costs_heat"]},
    "r9": {"theorems": ["concentrating_contradicts_thesis", "even_mixture_test"]},
    "r10": {"theorems": ["even_mixture_test", "even_mixture_rate"],
            "reason": "That thermalizing collapse laws have been proposed is cited and "
                      "belongs to the source review. The theorems cover the test."},
    "r11": {"theorems": ["convergence_suffices"]},
    "r12": {"theorems": ["equal_energies", "preferred_temperature_alone", "two_level_rates"]},
    "r13": {"theorems": ["fixing_passes", "normal_jumps_pass"]},
}

FORBIDDEN = {
    ".v": r"\b(Admitted|admit|Axiom|Axioms|Parameter|Parameters|Conjecture|Abort)\b",
    ".lean": r"\b(sorry|axiom|admit|native_decide|unsafe|implemented_by)\b",
}


def tools():
    """The environment for the provers, with the Lean launcher on the path."""
    home = Path.home() / ".elan/bin"
    path = os.environ.get("PATH", "")
    return dict(os.environ, PATH=f"{home}{os.pathsep}{path}" if home.is_dir() else path)


def scan(text, kind):
    """Refuse a proof file that leaves a goal open or declares an assumption."""
    code = re.sub(r"\(\*.*?\*\)", "", text, flags=re.S) if kind == ".v" else \
        re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
    found = re.search(FORBIDDEN[kind], code)
    if found:
        raise ValueError(f"The proof file contains {found.group(0)!r}")


def cited(coq_text, lean_text):
    """Each theorem has to exist and its file has to call the cited result."""
    for name in COQ:
        if not re.search(rf"^(Theorem|Lemma) {name}\b", coq_text, re.M):
            raise ValueError(f"{name} is absent from the Coq file")
    for name in LEAN_NAMES:
        if not re.search(rf"^theorem {name}\b", lean_text, re.M):
            raise ValueError(f"{name} is absent from the Lean file")
    for name, source in CITED.items():
        text = coq_text if name in COQ else lean_text
        if source not in text:
            raise ValueError(f"{name} no longer calls {source}")


def clauses(mapping=None, record=None):
    """Compare the clause list with the record of the sentence-by-sentence reading."""
    mapping = CLAUSES if mapping is None else mapping
    record = json.loads(RECORD.read_text(encoding="utf-8")) if record is None else record
    ids = [claim["id"] for claim in record["claims"] if claim.get("key") == KEY]
    if len(ids) != len(set(ids)) or set(ids) != set(mapping):
        raise ValueError("The clause list and the record name different clauses")
    known = set(COQ) | set(LEAN_NAMES)
    used = set()
    for clause, entry in mapping.items():
        names = entry.get("theorems", [])
        if not names and not entry.get("reason", "").strip():
            raise ValueError(f"{clause} has neither a theorem nor a reason")
        if set(entry) - {"theorems", "reason"} or set(names) - known:
            raise ValueError(f"{clause} names something that is not a checked theorem")
        used.update(names)
    if used != known:
        raise ValueError(f"Theorems tied to no clause: {sorted(known - used)}")
    return sorted(mapping, key=lambda clause: int(clause[1:]))


def verify_coq(output):
    """Compare the printed assumptions with the expected sets, theorem by theorem."""
    prelude, *blocks = re.split(r"(?m)^(?=Closed under the global context$|Axioms:$)", output)
    if prelude or len(blocks) != len(COQ):
        raise ValueError("Missing or unexpected Coq report")
    for (name, expected), block in zip(COQ.items(), blocks, strict=True):
        if block == "Closed under the global context\n":
            found = set()
        else:
            found = {line.split()[0].rstrip(":") for line in block.splitlines()[1:]
                     if line and not line[0].isspace()}
        if found != expected:
            raise ValueError(f"Changed assumptions in {name}: {sorted(found)}")


def verify_lean(output):
    expected = [f"'ThesisConsequences.{name}' depends on axioms: [{LEAN_AXIOMS}]"
                for name in LEAN_NAMES]
    if output.splitlines() != expected:
        raise ValueError("Unexpected Lean report:\n" + output[-2000:])


def run(command, cwd, env=None):
    result = subprocess.run(command, cwd=cwd, env=env or tools(), text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise ValueError(f"{command[-1]} did not compile:\n{result.stdout[-2000:]}")
    return result.stdout


def coq_imports(room):
    """Compile the files ThesisConsequences.v imports into an empty folder."""
    room = Path(room)
    (room / "Kernel").mkdir(parents=True)
    for target, source in SOURCES.items():
        (room / target).write_bytes((ROOT / source).read_bytes())
        run(["coqc", "-q", *LOAD, target], room)
    return room


def coq_report(room, text):
    """Compile one text of the Coq file and return what its theorems assume."""
    room = Path(room)
    (room / "ThesisConsequences.v").write_text(text, encoding="utf-8")
    run(["coqc", "-q", *LOAD, "ThesisConsequences.v"], room)
    modules = [target[:-2].replace("/", ".") for target in SOURCES] + ["ThesisConsequences"]
    (room / "Reports.v").write_text(
        "Require " + " ".join(modules) + ".\n" +
        "".join(f"Print Assumptions ThesisConsequences.{name}.\n" for name in COQ),
        encoding="utf-8")
    return run(["coqc", "-q", *LOAD, "Reports.v"], room)


def lean_imports(room):
    """Compile the two imported Lean files into an empty folder."""
    room = Path(room)
    room.mkdir(parents=True, exist_ok=True)
    env = dict(tools(), LEAN_PATH=str(room))
    for module in LEAN_IMPORTS:
        run(["lake", "env", "lean", "--root", str(HERE), "-o", str(room / f"{module}.olean"),
             str(HERE / f"{module}.lean")], LEAN, env)
    return room


def lean_report(room, text):
    """Compile one text of the Lean file and return everything it prints."""
    room = Path(room)
    source = room / "ThesisConsequences.lean"
    source.write_text(text, encoding="utf-8")
    result = lean_run(["lake", "env", "lean", "--root", str(room), str(source)], cwd=LEAN,
                      env=dict(tools(), LEAN_PATH=str(room)))
    if result.returncode:
        raise ValueError(f"{source.name} did not compile:\n{result.stdout[-2000:]}")
    return result.stdout


def collision(table):
    """Columns of a table, and the collision sum one step from the even spread."""
    n = len(table)
    columns = [sum(row[j] for row in table) for j in range(n)]
    return columns, sum((c / n) ** 2 for c in columns)


def witnesses():
    """Small exact cases of the sentences, independent of the proofs."""
    half = Q(1, 2)
    # Both states go to state 0. The set {0} stays and is entered from 1. The
    # rows sum to one, the columns do not, and the even spread concentrates.
    merge = ((Q(1), Q(0)), (Q(1), Q(0)))
    columns, lumpy = collision(merge)
    if [sum(row) for row in merge] != [1, 1] or columns != [2, 0] or lumpy != 1 or lumpy <= half:
        raise ValueError("The merging step should concentrate the even spread")
    # Every two-state table with entries in quarters: the even spread
    # concentrates exactly when some column fails to sum to one, and a kept
    # even spread leaves a closed set no entry.
    quarters = [Q(k, 4) for k in range(5)]
    for a, b in product(quarters, repeat=2):
        table = ((a, 1 - a), (b, 1 - b))
        columns, lumpy = collision(table)
        if (lumpy > half) != (columns != [1, 1]) or lumpy < half:
            raise ValueError("Collision test and column test disagree")
        if columns == [1, 1] and table[0][1] == 0 and table[1][0] != 0:
            raise ValueError("A kept even spread entered a closed set")
    # Two finite factors give a finite product.
    for m, o in product(range(1, 5), repeat=2):
        if len(set(product(range(m), range(o)))) != m * o:
            raise ValueError("Product count failed")
    # Equal energies: every weight is the same positive number w, so the
    # thermal spread is even whatever the temperature made w.
    for d in range(1, 7):
        for w in (Q(1, 7), Q(1), Q(9, 2)):
            if [w / (d * w)] * d != [Q(1, d)] * d:
                raise ValueError("Equal energies should give the even spread")
    # Two levels with upward rate a and downward rate b, at the even point.
    for a, b in product(quarters, repeat=2):
        rate = a * (1 - half) - b * half
        if (a < b and rate >= 0) or (a == b and rate != 0):
            raise ValueError("Two-level rate check failed")


def replay():
    coq_text = COQ_FILE.read_text(encoding="utf-8")
    lean_text = LEAN_FILE.read_text(encoding="utf-8")
    scan(coq_text, ".v")
    scan(lean_text, ".lean")
    cited(coq_text, lean_text)
    order = clauses()
    witnesses()
    with tempfile.TemporaryDirectory(prefix="consequences-") as work:
        coq = coq_report(coq_imports(Path(work) / "coq"), coq_text)
        verify_coq(coq)
        run(["coqchk", "-silent", *LOAD, "ThesisConsequences"], Path(work) / "coq")
        lean = lean_report(lean_imports(Path(work) / "lean"), lean_text)
        verify_lean(lean)
    return coq, lean, order


def main():
    coq, lean, order = replay()
    blocks = re.split(r"(?m)^(?=Closed under the global context$|Axioms:$)", coq)[1:]
    for name, block in zip(COQ, blocks, strict=True):
        print(f"ThesisConsequences.{name}:")
        print("".join("  " + line + "\n" for line in block.splitlines()), end="")
    print(lean, end="")
    for clause in order:
        entry = CLAUSES[clause]
        print(clause, ", ".join(entry.get("theorems", [])) or "no theorem: " + entry["reason"])
    print(KEY)
    return 0


if __name__ == "__main__":
    sys.exit(main())
