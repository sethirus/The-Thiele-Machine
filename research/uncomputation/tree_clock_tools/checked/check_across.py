"""Check the visit split at minimum stock and the separate h+3 case."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys

if __package__:
    from .certification import build_meter
    from .check_ten import FLOORS, compile_module
    from .make_bounds import generate
    from .formula_rows import source
else:
    from certification import build_meter
    from check_ten import FLOORS, compile_module
    from make_bounds import generate
    from formula_rows import source


def main():
    with TemporaryDirectory(prefix="tree-across-") as directory:
        work = Path(directory)
        build_meter(work)
        generate(work, 5, 7, 4, exclude=True)
        (work / "Rows.v").write_text(source(), encoding="utf-8")
        modules = []
        for name, count in (
            (FLOORS.stem, 8), ("TreeView", 2), ("Fold", 2), ("Crossing", 1),
            ("Recover", 1), ("Watch", 1), ("Exchange", 10), ("Lower5_7", 2),
            ("Across", 2), ("Meeting", 2), ("ParentVisit", 3),
            ("Savings", 4), ("Ladder", 2), ("Divide", 4),
            ("Fast", 17), ("Formula", 2), ("Rows", 6),
        ):
            modules.append(compile_module(work, name, count, name in {"Lower5_7", "Rows"}))
        run(["coqchk", "-bytecode-compiler", "yes", "-silent", *modules],
            cwd=work, check=True)
    run([sys.executable, "-m", "pytest", "-q", "--strict-backends",
         "--require-passes", "tests/test_tree_exchange.py", "tests/test_tree_meeting.py",
         "tests/test_tree_seven.py", "tests/test_threshold_reports.py",
         "tests/test_paper_tables.py::test_tree_and_mark_tables"],
        cwd=Path(__file__).resolve().parents[4], check=True)
    print("TREE-ACROSS")
    print("TREE-REACH")
    print("T35-ROOM")
    print("For h >= 2 at minimum stock, visiting by the deadline is equivalent "
          "to fitting both child optima and the final placement.")


if __name__ == "__main__":
    main()
