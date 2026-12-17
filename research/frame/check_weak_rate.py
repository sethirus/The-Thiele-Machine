"""Pin the exact question on S9 separately from the proof of the series estimate."""
import argparse
from base64 import b64decode
import json
from pathlib import Path
import subprocess

if __package__:
    from . import collective_rate as draft
else:
    import collective_rate as draft


def check_question(data):
    draft.source(data)
    raw = subprocess.check_output(
        ["pdftotext", "-raw", "-f", "15", "-l", "15", "-", "-"], input=data)
    page = " ".join(raw.decode().split())
    if not page.startswith("S9 ") or "Whether the optimal rate equals Λ(q2 ) is open." not in page:
        raise ValueError("Check the exact rate question on S9")
    # pdftotext -raw places the superscript directly after the base.
    if "At q = 0.9 and ε = 0.01, the bound at k = 5 is about 2245 time steps" not in page:
        raise ValueError("Check the five-wire comparison on S9")


def check_proof(report):
    if report.splitlines() != [
        f"'WeakRate.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        for name in ("bounds", "weak")
    ]:
        raise ValueError("Unexpected Lean dependencies or diagnostics: " + report)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument("--online", action="store_true")
    choice.add_argument("--pdf", type=Path)
    args = parser.parse_args()
    if args.online or args.pdf:
        if args.online:
            raw = subprocess.check_output([
                "gh", "api", f"repos/{draft.PROJECT}/contents/{draft.FILE}?ref={draft.REVISION}"])
            data = b64decode(json.loads(raw)["content"])
        else:
            data = args.pdf.read_bytes()
        check_question(data)
        print("Matched December draft, Theorem 1 passages and the question and five-wire comparison on S9.", flush=True)
    here = Path(__file__).resolve().parent
    lean = here.parents[1] / "monograph/checks/lean"
    proof = subprocess.run(["lake", "env", "lean", str(here / "WeakRate.lean")],
                           cwd=lean, stdout=subprocess.PIPE, text=True)
    if proof.returncode:
        raise RuntimeError(proof.stdout)
    check_proof(proof.stdout)
    print("WeakRate.bounds and WeakRate.weak checked")


if __name__ == "__main__":
    main()
