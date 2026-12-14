"""Rebuild both finite no-entry proofs, including the older restricted models."""
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REPORTS = ("no_entry", "back", "inverse", "support")
COQ = ("NoisyChairs", "QuantumChairs", "GibbsGap")
CLAIMS = ("noisy_chairs", "raise_concentrates_uniform", "no_merge_no_concentration",
          "quantum_chairs", "gibbs_strict")


def check_coq(output):
    closed = "Closed under the global context\n"
    before, header, body = output.partition("Axioms:\n")
    names = [line.split()[0].rstrip(":") for line in body.splitlines()
             if line and not line[0].isspace()]
    expected = ["ClassicalDedekindReals.sig_forall_dec", "ClassicalDedekindReals.sig_not_dec",
                "FunctionalExtensionality.functional_extensionality_dep", "Classical_Prop.classic"]
    if before != closed * 4 or not header or sorted(names) != sorted(expected):
        raise ValueError("Unexpected Coq assumptions for the four finite results or Gibbs gap")


def check_lean(output):
    expected = [f"'Chairs.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for name in REPORTS]
    if output.splitlines() != expected:
        raise ValueError("Unexpected Lean assumptions for real probabilities or linear maps")


def main():
    with TemporaryDirectory(prefix="chairs-") as tmp:
        for name in COQ:
            src = ROOT / "minimal" / (name + ".v")
            shutil.copyfile(src, Path(tmp) / src.name)
            subprocess.run(["coqc", "-q", "-noglob", src.name], cwd=tmp, check=True)
        (Path(tmp) / "Reports.v").write_text(
            "Require Import " + " ".join(COQ) + ".\n" +
            "".join(f"Print Assumptions {claim}.\n" for claim in CLAIMS))
        result = subprocess.run(["coqc", "-q", "-noglob", "Reports.v"], cwd=tmp, check=True,
                                stdout=subprocess.PIPE, text=True)
        check_coq(result.stdout)
        subprocess.run(["coqchk", "-silent", *COQ], cwd=tmp, check=True)
        result = subprocess.run(
            ["lake", "env", "lean", "--root", str(HERE), "-o", str(Path(tmp) / "Chairs.olean"),
             str(HERE / "Chairs.lean")],
            cwd=ROOT / "monograph/checks/lean", check=True, stdout=subprocess.PIPE, text=True)
        check_lean(result.stdout)
    print("Checked the finite probability table, inverse and support, with the older Coq cases.")


if __name__ == "__main__":
    main()
