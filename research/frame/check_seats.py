"""Check the lower bounds, finite buttons and bit conversion for rows 92 and 96."""
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SOURCES = {"minimal/HeatOrRoom.v": 9, "monograph/checks/ch21_room.v": 3}


def check_reports(output):
    all_three = "[propext, Classical.choice, Quot.sound]"
    names = ("itinerary", "build", "noPress", "empty", "bits")
    expected = [f"'Seats.{name}' depends on axioms: " +
                ("[propext, Quot.sound]" if name == "itinerary" else all_three)
                for name in names]
    if output.splitlines() != expected:
        raise ValueError("Missing or unexpected finite reset report")


def main():
    with TemporaryDirectory(prefix="seats-") as tmp:
        for name, count in SOURCES.items():
            path = Path(name)
            shutil.copyfile(ROOT / path, Path(tmp) / path.name)
            result = subprocess.run(["coqc", "-q", "-noglob", path.name],
                                    cwd=tmp, check=True, stdout=subprocess.PIPE, text=True)
            if result.stdout.splitlines() != ["Closed under the global context"] * count:
                raise ValueError(f"Unexpected Coq reports for {path}")
            subprocess.run(["coqchk", "-silent", path.stem], cwd=tmp, check=True)
        result = subprocess.run(
            ["lake", "env", "lean", "--root", str(HERE), "-o", str(Path(tmp) / "Seats.olean"),
             str(HERE / "Seats.lean")], cwd=ROOT / "monograph/checks/lean",
            check=True, stdout=subprocess.PIPE, text=True)
        check_reports(result.stdout)
    print("Checked the finite reset lower bounds, constructions and bit comparison.")


if __name__ == "__main__":
    main()
