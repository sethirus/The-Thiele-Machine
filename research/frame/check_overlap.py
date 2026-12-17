"""Replay the clean projection, power bound and optional source comparison."""
import argparse
from base64 import b64decode
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CHECKS = ROOT / "monograph/checks"
COQ = ((ROOT / "coq/kernel/nfi/UniversalCertificationCost.v", 1),
       (CHECKS / "ch22_toll.v", 152), (CHECKS / "ch22_mixexact.v", 63),
       (HERE / "Overlap.v", 3))
REPORTS = ("lower", "atWall", "unrestricted", "loss", "sparse")
REV = "6ee99d6b692ebb57702f49697058593b6686d2d9"
FILES = {
    "BlockSim": "414dacddace88245dc1964eab8a417c16fbb0c9116bf3b5eb74b1228ff1b659b",
    "CriticalRoot": "e2d0d7998b0a8cd7bffe65eb039a5ef25b5d68af1f8b7db6c7482d71e38f5432",
    "Final": "528cd80ab0925329287a4426bdc0839b3e2aeaeb708264c66ff2f54a19ec9f57",
    "GrowthRate": "4e63c74cec74165853845a2afca25e6a076902aa79b1fcbf0c15f2337afd0988",
    "KappaAttainment": "ffaebc51f08906873a40d60b12d05398226535e42b86140cd446230ec53e9f82",
    "RowExact": "05cc7997b5688d1274a136007ab09fcd46cdacb307299bf02f4af27ef669979c",
}


def check_sources():
    for name, digest in FILES.items():
        url = f"repos/yokoyama-lab/reversible-pebbling/contents/RevPebbling/{name}.lean?ref={REV}"
        raw = b64decode(subprocess.check_output(["gh", "api", url, "--jq", ".content"]))
        if sha256(raw).hexdigest() != digest:
            raise ValueError(f"Recheck comparison for {name}")
    print("All six Yokoyama source files match the editions inspected.")


def reports(command, cwd, expected):
    out = subprocess.check_output(command, cwd=cwd, text=True)
    if out.splitlines() != expected:
        raise ValueError(f"Unexpected proof report for {command[-1]}\n{out}")


def witness(moves, target=None):
    rows = [set() for _ in range(5)]
    peak_ticks = 0
    for tick, move in enumerate(moves, 1):
        i = "ABCDE".index(move[0])
        j = int(move[1:])
        if not 1 <= j <= 16 or (j > 1 and not any(
                r != i and w == {j-1} for r, w in enumerate(rows))):
            raise ValueError(f"missing key at tick {tick}")
        rows[i] ^= {j}
        if sum(max(0, len(w)-1) for w in rows) > 1:
            raise ValueError(f"overlapping pairs at tick {tick}")
        peak_ticks += len(set.union(*rows)) == 6
    if target is not None and rows["ABCDE".index(target)] != {16}:
        raise ValueError("wrong target row")
    if len(moves) != 67 or [w for w in rows if w] != [{16}] or peak_ticks != 19:
        raise ValueError("wrong clean endpoint, time or live support")


def clock():
    moves = (HERE / "overlap.md").read_text().split("```text")[1].split("```")[0].split()
    printed = (CHECKS.parent / "overlap_clock.tex").read_text().split(r"\begin{array}")[1]
    printed = printed.split(r"\end{array}")[0].splitlines()[1:]
    slips = [slip for line in printed
             for slip in line.split(r"\mathrm{")[1].split("}")[0].split("\\ ")]
    if moves != slips:
        raise ValueError("printed flips differ from the clean witness")
    witness(moves, target="D")
    with TemporaryDirectory() as scratch:
        exe = Path(scratch) / "distance"
        subprocess.run(["g++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror",
                        str(HERE / "overlap_clock.cpp"), "-o", str(exe)], check=True)
        rows = subprocess.check_output([exe], text=True).splitlines()
    last = [rows[i-1:i+1] for i, row in enumerate(rows) if "distance" in row]
    if last != [["0 through 70 5998 554", "0 distance 71"],
                ["1 through 66 116824 13564", "1 distance 67"],
                ["5 through 66 9115354 1041546", "5 distance 67"]]:
        raise ValueError(f"unexpected intersection or component count {last}")
    print("Clean 16, five registers. Zero pairs 71, one pair 67, unrestricted 67.")


def replay():
    with TemporaryDirectory() as scratch:
        tmp = Path(scratch)
        for source, count in COQ:
            (tmp / source.name).write_bytes(source.read_bytes())
            reports(["coqc", "-q", "-noglob", source.name], tmp,
                    ["Closed under the global context"] * count)
        subprocess.run(["coqchk", "-silent", "-bytecode-compiler", "yes", "Overlap"],
                       cwd=tmp, check=True)
        print("Coq checked the clean projection, including the full strip dependencies.")
        reports(["lake", "env", "lean", "--root", str(HERE), "-o", str(tmp / "OverlapRate.olean"),
                 str(HERE / "OverlapRate.lean")], CHECKS / "lean",
                [f"'OverlapRate.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                 for name in REPORTS])
        print("Lean checked the finite power bounds and conditional limit.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--online", action="store_true", help="also compare the six upstream sources")
    cli.add_argument("--clock-only", action="store_true", help="only check the witness and distances")
    args = cli.parse_args()
    if args.online:
        check_sources()
    clock()
    if not args.clock_only:
        replay()
