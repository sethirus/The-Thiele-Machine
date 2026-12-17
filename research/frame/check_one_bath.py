"""Rebuild the two parts of 116b. No historical source sign-off."""
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
BASE = {"ClassicalDedekindReals.sig_forall_dec",
        "FunctionalExtensionality.functional_extensionality_dep"}
FULL = BASE | {"ClassicalDedekindReals.sig_not_dec", "Classical_Prop.classic"}
PROOFS = {
    "ch23_wiping": dict.fromkeys(
        ("a_wipe_lands_two_on_one", "a_wipe_clears_every_round", "clearing_takes_room",
         "n_bits_take_n_blank_bits", "a_swap_clears_it"), set()),
    "OneBath": {
        "cycle_budget": FULL, "final_information": FULL, "independent_start": FULL,
        "no_work": FULL, "Correlated.conserve": FULL, "Correlated.starts": BASE,
        "Correlated.use_correlation": FULL,
    },
}


def verify(text):
    prefix, *reports = re.split(r"(?m)^(?=Closed under the global context$|Axioms:$)", text)
    if prefix:
        raise ValueError(prefix)
    names = [(module + "." + key, assumptions) for module, entries in PROOFS.items()
             for key, assumptions in entries.items()]
    for (name, expected), report in zip(names, reports, strict=True):
        if not expected:
            if report != "Closed under the global context\n":
                raise ValueError(name)
            continue
        found = [line.split()[0].rstrip(":") for line in report.splitlines()[1:]
                 if line and not line[0].isspace()]
        if not report.startswith("Axioms:\n") or sorted(expected) != sorted(found):
            raise ValueError((name, found))


def replay():
    with TemporaryDirectory(prefix="one-bath-") as tmp:
        work = Path(tmp)
        for module in ("ch20_heat_floor_proof", *PROOFS):
            folder = "research/frame" if module == "OneBath" else "monograph/checks"
            shutil.copyfile(ROOT / folder / (module + ".v"), work / (module + ".v"))
        (work / "Report.v").write_text("Require " + " ".join(PROOFS) + ".\n" +
            "".join(f"Print Assumptions {module}.{name}.\n"
                    for module, names in PROOFS.items() for name in names))
        for module in ("ch20_heat_floor_proof", *PROOFS, "Report"):
            report = subprocess.check_output(["coqc", "-q", "-noglob", module + ".v"],
                                             cwd=work, text=True)
        verify(report)
        subprocess.run(["coqchk", "-silent", "Report"], cwd=work, check=True)
    print("Five tape results and seven cycle and example results checked.")


if __name__ == "__main__":
    replay()
