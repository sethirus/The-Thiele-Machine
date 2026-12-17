"""Rebuild the cut argument and the price comparison, including the imported proofs."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import check_overlap as base
else:
    import check_overlap as base


def replay():
    with TemporaryDirectory(prefix="bins-") as directory:
        work = Path(directory)
        for src, count in (*base.COQ, (base.HERE / "Bins.v", 5)):
            (work / src.name).write_bytes(src.read_bytes())
            base.reports(["coqc", "-q", "-noglob", src.name], work,
                         ["Closed under the global context"] * count)
        subprocess.run(["coqchk", "-silent", "-bytecode-compiler", "yes", "Bins"],
                       cwd=work, check=True)
        print("Coq checked the fixed cuts, legal walk and clean price.", flush=True)
        for module, results in (("OverlapRate", base.REPORTS),
                                ("BinRate", ("projectedLoss", "projected"))):
            out = subprocess.check_output(
                ["lake", "env", "lean", "--root", str(base.HERE),
                 "-o", str(work / (module + ".olean")), str(base.HERE / (module + ".lean"))],
                cwd=base.CHECKS / "lean", env={**os.environ, "LEAN_PATH": str(work)}, text=True)
            expected = [f"'OverlapRate.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                        for name in results]
            if out.splitlines() != expected:
                raise ValueError(f"Unexpected assumption report in {module}: {out}")
        print("Lean checked the loss of levels and the conditional limit.")


if __name__ == "__main__":
    replay()
