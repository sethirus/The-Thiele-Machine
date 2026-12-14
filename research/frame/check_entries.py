"""Replay ledger 91c from the phase channel and independently from block weights."""
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from .check_memory import reports
else:
    from check_memory import reports

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LEAN = ROOT / "monograph/checks/lean"
CLAIMS = ("tick_keeps_at_most", "tick_takes_share", "tick_exact_dist1", "tick_equality_only")


def entry_reports(output):
    expected = [f"'Entries.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for name in ("positive", "entry", "square", "fair", "lost")]
    if output.splitlines() != expected:
        raise ValueError("Missing or unexpected phase entry report")


def main():
    with TemporaryDirectory(prefix="entries-") as tmp:
        work = Path(tmp)
        source = "ch21_dephasing_share"
        shutil.copyfile(LEAN.parent / (source + ".v"), work / (source + ".v"))
        subprocess.run(["coqc", "-q", "-noglob", source + ".v"], cwd=work,
                       stdout=subprocess.DEVNULL, check=True)
        (work / "Reports.v").write_text(
            f"Require Import {source}.\n" +
            "".join(f"Print Assumptions {name}.\n" for name in CLAIMS))
        result = subprocess.run(["coqc", "-q", "-noglob", "Reports.v"], cwd=work,
                                stdout=subprocess.PIPE, text=True, check=True)
        reports(result.stdout, len(CLAIMS))
        subprocess.run(["coqchk", "-silent", source], cwd=work, check=True)
        subprocess.run(["lake", "build", "ThieleBook.SealedMemory"], cwd=LEAN, check=True)
        result = subprocess.run(
            ["lake", "env", "lean", "--root", str(HERE), "-o", str(work / "Entries.olean"),
             str(HERE / "Entries.lean")], cwd=LEAN, check=True, text=True, stdout=subprocess.PIPE)
        entry_reports(result.stdout)
    print("Checked five channel results and four independent block-weight results.")


if __name__ == "__main__":
    main()
