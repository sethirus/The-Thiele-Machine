"""Recreate both directions of the eleven-place clean-clock proof from source."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

if __package__:
    from .certification import build_meter
else:
    from certification import build_meter

if __package__:
    from .check_ten import FLOORS, compile_module
    from .large_sides import generate, PARTS
    from .peak_prices import combined
else:
    from check_ten import FLOORS, compile_module
    from large_sides import generate, PARTS
    from peak_prices import combined


def tables(work):
    graph, paths = generate(work, 11)
    cells = sum(f.read_text().count("(Some ") for f in work.glob("G[0-9]*.v"))
    if cells != 5417821:
        raise ValueError(f"Unexpected ordered grid size: {cells}")
    if (len(graph), sum(map(len, paths.values()))) != (66543, 1001817):
        raise ValueError("Unexpected number of cards or slips")
    bills = combined((paths[i].items() for i, (_, marked, _) in graph.items() if marked),
                     11, 3)
    if bills != (871, 787, 783, 787, 795):
        raise ValueError(f"Pair prices by smaller load disagree: {bills}")
    print("Discounted offers by smaller load:", bills, flush=True)


def main():
    with TemporaryDirectory(prefix="tree-eleven-") as directory:
        build_meter(directory)
        work = Path(directory)
        tables(work)
        for name, reports in (
            (FLOORS.stem, 8), ("TreeView", 2), ("Fold", 2), ("GridCode", 1), ("Fast", 17),
            ("Crossing", 1), ("Quick", 1), ("Join", 1), ("Fork", 1), ("Eleven", 1),
        ):
            compile_module(work, name, reports)
        with ThreadPoolExecutor(max_workers=2) as pool:
            jobs = [pool.submit(compile_module, work, f"G{i}", 0, True)
                    for i in range(PARTS[11])]
            for job in jobs:
                job.result()
            compile_module(work, "Sides11", 3, True)
            compile_module(work, "Slips11", 0, True)
            jobs = [pool.submit(compile_module, work, name, 1)
                    for name in ("Ready11", "Meet11")]
            for job in jobs:
                job.result()
        compile_module(work, "Time11", 1)
        print("Checking Time11 and dependencies", flush=True)
        run(["coqchk", "-silent", "-bytecode-compiler", "yes", "Time11"],
            cwd=work, check=True)
    print("Height six, eleven places. Checked a clean finish in 783 and excluded all shorter ones.")


if __name__ == "__main__":
    main()
