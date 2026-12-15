"""Compile and replay a finite Chapter 22 distance certificate.

The four-register and tree games replay a certificate file through a verifier
extracted from Coq to OCaml. The five-register game reads no certificate: its
layers are rebuilt and checked inside the Coq kernel by
monograph/checks/certificates/plain_five_replay.v, with vm_compute and no
extraction, so only coqc is needed.
"""
import argparse
import lzma
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CHECKS = ROOT / "monograph" / "checks"
# A shared four-core machine took 162 minutes for the second compilation alone.
FIVE_REPLAY_SECONDS = 240 * 60


def replay_five_in_kernel():
    """Compile ch22_mixexact.v, then the kernel replay that imports it."""
    with tempfile.TemporaryDirectory(prefix="thiele-distance-") as tmp:
        work = Path(tmp)
        shutil.copyfile(CHECKS / "ch22_mixexact.v", work / "ch22_mixexact.v")
        shutil.copyfile(CHECKS / "certificates" / "plain_five_replay.v", work / "plain_five_replay.v")
        subprocess.run(["coqc", "ch22_mixexact.v"], cwd=work, check=True, stdout=subprocess.DEVNULL)
        out = subprocess.run(["coqc", "plain_five_replay.v"], cwd=work, check=True,
                             capture_output=True, text=True, timeout=FIVE_REPLAY_SECONDS).stdout
        if out.splitlines() != ["Closed under the global context"] * 3:
            raise SystemExit(f"kernel replay left assumptions:\n{out}")
        print("The Coq kernel rebuilt and accepted every five-register layer through tick 104.")


def verify(game):
    if game == "five":
        replay_five_in_kernel()
        return
    proof = "ch22_mixexact" if game == "four" else "ch22_toll"
    with tempfile.TemporaryDirectory(prefix="thiele-distance-") as tmp:
        work = Path(tmp)
        if proof == "ch22_toll":
            kernel = ROOT / "coq/kernel/nfi/UniversalCertificationCost.v"
            shutil.copyfile(kernel, work / kernel.name)
            subprocess.run(["coqc", kernel.name], cwd=work, check=True, stdout=subprocess.DEVNULL)
        shutil.copyfile(CHECKS / f"{proof}.v", work / f"{proof}.v")
        subprocess.run(["coqc", f"{proof}.v"], cwd=work, check=True, stdout=subprocess.DEVNULL)
        if game == "tree":
            shutil.copyfile(CHECKS / "certificates" / "pace_groups.v", work / "pace_groups.v")
            subprocess.run(["coqc", "pace_groups.v"], cwd=work, check=True)
        print(*verify_extracted(game, work), sep="\n")


def verify_extracted(game, work):
    """Use only in the fresh directory where the proof was just compiled."""
    if game not in ("four", "tree"):
        raise ValueError("only the four-register and tree checks use extraction")
    clock = game == "four"
    proof = "ch22_mixexact" if clock else "ch22_toll"
    target = "ClockLayers.check_four" if clock else "TreeLayers.check_height_five TreeLayers.check_small_pace"
    libraries = "ExtrOcamlZInt" if clock else "Arith"
    arithmetic = "" if clock else '''
Extract Constant Nat.div => "fun a b -> if b=0 then 0 else a / b".
Extract Constant Nat.modulo => "fun a b -> if b=0 then a else a mod b".
Extract Constant Nat.odd => "fun a -> a land 1 = 1".
Extract Constant Nat.min => "Stdlib.min".
Extract Constant Nat.max => "Stdlib.max".
'''
    certificates = [(f"plain_{game}", [])] if clock else [
        ("tree_five_seven", ["7"]), ("tree_five_eight", ["8"]), ("tree_five_nine", ["9"]),
        ("pace_four", ["pace4"]), ("pace_five", ["pace5"])
    ]
    (work / "Extract.v").write_text(
        f"Require Import {proof}.\n"
        f"From Coq Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt {libraries}.\n"
        f'{arithmetic}Extraction "checker.ml" {target}.\n'
    )
    subprocess.run(["coqc", "Extract.v"], cwd=work, check=True)
    for name in ["layer_table.ml", f"check_ch22_{game}_layers.ml"]:
        shutil.copyfile(ROOT / "scripts" / name, work / name)
    subprocess.run(["ocamlopt", "-O3", "-o", "verify", "layer_table.ml", "checker.mli", "checker.ml",
                     f"check_ch22_{game}_layers.ml"], cwd=work, check=True)
    results = []
    for name, args in certificates:
        with lzma.open(CHECKS / "certificates" / f"{name}.layers.xz", "rb") as src:
            with (work / "rows").open("wb") as dst:
                shutil.copyfileobj(src, dst)
        result = subprocess.run([str(work / "verify"), *args, "rows"], cwd=work, check=True,
                                stdout=subprocess.PIPE, text=True)
        results.extend(result.stdout.splitlines())
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("game", choices=["four", "five", "tree"])
    verify(parser.parse_args().game)
