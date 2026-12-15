"""Replay the printed static voting model and the storage and fee schedules."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
SOURCES = {
    f"Kernel.{module}": f"coq/kernel/reductions/{module}.v"
    for module in ("CasperFFG", "CasperRecordReading", "CasperForkWitness", "EVMStorageGas")
}
SOURCES["CopyChecks"] = "research/frame/CopyChecks.v"
SOURCES.update({
    "Kernel.CommitmentPredicateAdequacy": "coq/kernel/nfi/CommitmentPredicateAdequacy.v",
    "Kernel.ObservationPolicy": "coq/kernel/frontier/ObservationPolicy.v",
    **{f"Kernel.{module}": f"coq/kernel/reductions/{module}.v" for module in (
        "GasMetering", "TPMQuoteGap", "RFC9162MerkleTarget", "RFC9162Merkle",
        "NeculaPCCTarget", "NeculaPCC")},
    "FiveEvents": "research/frame/FiveEvents.v",
})
EXAMPLES = "monograph/checks/ch18_five_systems.py"
ROWS = {
    "five-count": ("FiveEvents.table_exact", "FiveEvents.fifteen",
                   "Kernel.GasMetering.gas_schedule_exactness",
                   "Kernel.TPMQuoteGap.quote_cannot_attest_unmeasured_state",
                   "Kernel.RFC9162Merkle.rfc9162_example_inclusion_d3",
                   "Kernel.RFC9162Merkle.rfc9162_example_consistency_4_7",
                   "Kernel.NeculaPCC.pcc_checker_accepts_iff_vc"),
    "copy-not-system": ("FiveEvents.scope_matters",),
    "casper": ("Kernel.CasperFFG.accountable_safety", "CopyChecks.Weighted.union_bound",
               "CopyChecks.Weighted.monotone", "CopyChecks.Weighted.overlap",
               "CopyChecks.Weighted.one_third"),
    "casper-examples": ("Kernel.CasperForkWitness.casper_fork_exists",
                        "Kernel.CasperForkWitness.casper_fork_slashable",
                        "CopyChecks.Small.only_vote", "CopyChecks.Small.half_forks",
                        "CopyChecks.Small.exact_voter"),
    "gas-floor": ("Kernel.EVMStorageGas.empty_slot_invariant",
                  "Kernel.EVMStorageGas.persistent_write_priced",
                  "CopyChecks.Prices.commute", "CopyChecks.Prices.preserved",
                  "CopyChecks.Prices.storage"),
    "gas-arith": ("Kernel.EVMStorageGas.revoked_write_nearly_free",
                  "CopyChecks.Prices.transaction"),
    "base-fee": ("CopyChecks.Prices.ends", "CopyChecks.Prices.rounding"),
}
REAL = {"ClassicalDedekindReals.sig_forall_dec",
        "FunctionalExtensionality.functional_extensionality_dep"}


def check_reports(names, text):
    reports = re.split(r"^(Closed under the global context|Axioms:)\n", text, flags=re.M)
    if reports[0] or len(reports) != 1 + 2 * len(names):
        raise ValueError("missing or extra dependency report")
    for name, header, body in zip(names, reports[1::2], reports[2::2]):
        allowed = REAL if name.startswith("CopyChecks.Weighted.") else set()
        found = [line.split()[0].rstrip(":") for line in body.splitlines()
                 if line and not line[0].isspace()]
        if ((header == "Axioms:") != bool(allowed) or sorted(found) != sorted(allowed)
                or (not allowed and body)):
            raise ValueError(f"{name}: unexpected dependencies {found}")


def check_table(book):
    """Decode every printed cell independently of the Coq event model."""
    start = r"\textbf{System} & \textbf{Fee at write}"
    if book.count(start) != 1:
        raise ValueError("Missing or repeated fee table")
    table = book.split(start)[1].split(r"\endlastfoot", 1)[1].split(r"\end{longtable}", 1)[0]
    rows = [line.split(" & ") for line in table.splitlines() if " & " in line]
    if [r[0] for r in rows] != ["Casper finality", "Gas", "Attestation",
                                  "Transparency", "Proof-carrying code"]:
        raise ValueError("Changed system list")
    filled = []
    for row in rows:
        if len(row) != 5:
            raise ValueError("Incomplete fee table")
        for name, cell in zip(("fee", "bond", "budget"), row[1:4]):
            if cell not in ("None", "None across blocks", "None on the quoted registers",
                            "None on those registers", "None required"):
                filled.append((row[0], name, cell))
    if filled != [("Casper finality", "bond", "Stake liable for conflicting votes"),
                  ("Gas", "fee", "20,000 for a fresh slot, plus cold access if due")]:
        raise ValueError("Changed classification")
    for fact in ("separate penalty for prolonged inactivity", "gas allowance is renewed each block",
                 "There's no lifetime budget on any of the five selected events"):
        if fact not in book:
            raise ValueError(f"Missing scope condition {fact}")


def replay():
    check_table((ROOT / "monograph/monograph.tex").read_text())
    names = [name for row in ROWS.values() for name in row]
    flags = ["-R", "Kernel", "Kernel"]
    with tempfile.TemporaryDirectory(prefix="voting-") as tmp:
        Path(tmp, "Kernel").mkdir()
        for module, path in SOURCES.items():
            local = module.replace(".", "/") + ".v"
            Path(tmp, local).write_bytes((ROOT / path).read_bytes())
            subprocess.run(["coqc", "-q", *flags, local], cwd=tmp,
                           stdout=subprocess.DEVNULL, check=True)
        Path(tmp, "Reports.v").write_text(
            "Require " + " ".join(SOURCES) + ".\n"
            + "".join(f"Print Assumptions {name}.\n" for name in names))
        result = subprocess.run(["coqc", "-q", *flags, "Reports.v"], cwd=tmp,
                                stdout=subprocess.PIPE, text=True, check=True)
        check_reports(names, result.stdout)
        subprocess.run(["coqchk", "-silent", *flags, *SOURCES, "Reports"], cwd=tmp, check=True)
    examples = subprocess.run([sys.executable, EXAMPLES], cwd=ROOT, text=True,
                              stdout=subprocess.PIPE, check=True)
    if examples.stdout.splitlines() != ["casper forks checked: 16384 + 158", "failures: 0 []"]:
        raise ValueError("The chapter 18 examples changed")
    return ("L-65",) + tuple("X:thiele_machine_math_spec:spec:" + key for key in ROWS)


if __name__ == "__main__":
    print(*replay(), sep="\n")
