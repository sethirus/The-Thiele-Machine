"""Replay the independent polynomial bound and identify the separate search report."""
from hashlib import sha256
from pathlib import Path
import os
import subprocess
from tempfile import TemporaryDirectory
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[2]
REV = "6ee99d6b692ebb57702f49697058593b6686d2d9"
TREE = "tree-pebbling-lean/TreePebbling"
REPORT = "exact-rev-complexity/p5/h8/RESULT.md"
DIGESTS = {
    "Game": "df91e874083c5741c328c894aa0e36c7e38c0193e8442bc4a9729d2883aed1be",
    "Strat": "676f8526a3ad05eb55890d6fe56c5b53bd1ddab8a7884daa3b91e5697378c9c4",
    "CBT": "2026ce2c6725f8c3d8029c2dbbb037cf5f61582bb8a57dbd2ae2c7b9cda5334d",
}
REPORT_HASH = "add561ee0f74e27e8c69610002e32bbbd0e72986b1597984f53064e564ed3b4e"
RESULTS = ("M_Rb_le_three_pow", "cbt_M_le", "cbt_M_le_card_pow", "cbt_M_le_rpow")


def source(path, digest):
    url = f"repos/yokoyama-lab/reversible-pebbling/contents/projects/{path}?ref={REV}"
    try:
        data = subprocess.check_output(["gh", "api", "-H", "Accept: application/vnd.github.raw+json", url], stderr=subprocess.DEVNULL)
    except (OSError, subprocess.CalledProcessError):
        # The same file at the same pinned revision from the public raw host.
        # The digest below decides either way.
        raw = f"https://raw.githubusercontent.com/yokoyama-lab/reversible-pebbling/{REV}/projects/{path}"
        with urlopen(raw, timeout=60) as response:
            data = response.read()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Source mismatch in {path}")
    return data


def check():
    # Fetch only the three reviewed sources. No upstream build scripts or objects.
    with TemporaryDirectory(prefix="tree-comparison-") as directory:
        work = Path(directory)
        (work / "TreePebbling").mkdir()
        for module, digest in DIGESTS.items():
            raw = source(f"{TREE}/{module}.lean", digest)
            (work / f"TreePebbling/{module}.lean").write_bytes(raw)
        source(REPORT, REPORT_HASH)
        print("Search report identified by digest only. No search replay.", flush=True)
        audit = "import TreePebbling.CBT\n" + "".join(
            f"#print axioms P5Tree.{name}\n" for name in RESULTS)
        (work / "Audit.lean").write_text(audit, encoding="utf-8")
        for module in [*(f"TreePebbling/{name}" for name in DIGESTS), "Audit"]:
            result = subprocess.check_output(
                ["lake", "env", "lean", "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3",
                 "--root", str(work), "-o", str(work / (module + ".olean")),
                 str(work / (module + ".lean"))],
                cwd=ROOT / "monograph/checks/lean", text=True,
                env={**os.environ, "LEAN_PATH": str(work), "LEAN_NUM_THREADS": "2"})
            if module == "Audit":
                expected = [f"'P5Tree.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                            for name in RESULTS]
                if result.splitlines() != expected:
                    raise ValueError(f"Unexpected dependencies in the tree comparison: {result}")
                print(result, end="")


if __name__ == "__main__":
    check()
