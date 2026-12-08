"""Compile and replay a finite Chapter 22 distance certificate."""
import argparse
import lzma
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CHECKS = ROOT / "monograph" / "checks"


def verify(game):
    clock = game in {"four", "five"}
    proof = "ch22_mixexact" if clock else "ch22_toll"
    target = "ClockLayers.check_four" if clock else "TreeLayers.check_height_five TreeLayers.check_small_pace"
    if game == "five":
        target = "PairReduction.check_five"
    libraries = "ExtrOcamlZInt" if clock else "Arith"
    arithmetic = "" if clock else '''
Extract Constant Nat.div => "fun a b -> if b=0 then 0 else a / b".
Extract Constant Nat.modulo => "fun a b -> if b=0 then a else a mod b".
Extract Constant Nat.odd => "fun a -> a land 1 = 1".
Extract Constant Nat.min => "Stdlib.min".
Extract Constant Nat.max => "Stdlib.max".
'''
    if game == "five":
        arithmetic = """
Extract Constant N.log2 => "Layer_table.log2".
Extract Constant N.eqb => "(=)".
Extract Constant N.lxor => "(lxor)".
Extract Constant N.land => "(land)".
Extract Constant N.lor => "(lor)".
Extract Constant N.ldiff => "fun a b -> a land (lnot b)".
Extract Constant N.shiftl => "(lsl)".
Extract Constant N.to_nat => "fun n -> n".
Extract Constant N.of_nat => "fun n -> n".
"""
        libraries += " NArith"
    certificates = [(f"plain_{game}", [])] if clock else [
        ("tree_five_seven", ["7"]), ("tree_five_eight", ["8"]), ("tree_five_nine", ["9"]),
        ("pace_four", ["pace4"]), ("pace_five", ["pace5"])
    ]
    with tempfile.TemporaryDirectory(prefix="thiele-distance-") as tmp:
        work = Path(tmp)
        shutil.copyfile(CHECKS / f"{proof}.v", work / f"{proof}.v")
        (work / "Extract.v").write_text(
            f"Require Import {proof}.\n"
            f"From Coq Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt {libraries}.\n"
            f'{arithmetic}Extraction "checker.ml" {target}.\n'
        )
        subprocess.run(["coqc", f"{proof}.v"], cwd=work, check=True, stdout=subprocess.DEVNULL)
        if game == "tree":
            shutil.copyfile(CHECKS / "certificates" / "pace_groups.v", work / "pace_groups.v")
            subprocess.run(["coqc", "pace_groups.v"], cwd=work, check=True)
        subprocess.run(["coqc", "Extract.v"], cwd=work, check=True)
        for name in ["layer_table.ml", f"check_ch22_{game}_layers.ml"]:
            shutil.copyfile(ROOT / "scripts" / name, work / name)
        subprocess.run(["ocamlopt", "-O3", "-o", "verify", "layer_table.ml", "checker.mli", "checker.ml",
                         f"check_ch22_{game}_layers.ml"], cwd=work, check=True)
        for name, args in certificates:
            with lzma.open(CHECKS / "certificates" / f"{name}.layers.xz", "rb") as src:
                with (work / "rows").open("wb") as dst:
                    shutil.copyfileobj(src, dst)
            subprocess.run([str(work / "verify"), *args, "rows"], cwd=work, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("game", choices=["four", "five", "tree"])
    verify(parser.parse_args().game)
