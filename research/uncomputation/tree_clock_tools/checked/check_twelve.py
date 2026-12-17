"""Source-only lower and upper proof in twelve places on the 127-node tree."""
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
    from .twelve_slots import generate, GRID_MODULES, OFFER_MODULES
    from .peak_prices import combined
else:
    from check_ten import FLOORS, compile_module
    from twelve_slots import generate, GRID_MODULES, OFFER_MODULES
    from peak_prices import combined


def tables(work):
    graph, paths = generate(work)
    cells = sum(f.read_text().count("(Some ") for f in work.glob("G[0-9]*.v"))
    if cells != 17614861:
        raise ValueError(f"Unexpected ordered grid size: {cells}")
    if (len(graph), sum(map(len, paths.values()))) != (111788, 3987054):
        raise ValueError("Unexpected number of cards or slips")
    bills = combined((paths[i].items() for i, (_, marked, _) in graph.items() if marked),
                     12, 4)
    if bills != (777, 727, 723, 723, 723):
        raise ValueError(f"Pair prices by smaller load disagree: {bills}")
    print("Discounted offers by smaller load:", bills, flush=True)


def pieces(work, prefix, count):
    with ThreadPoolExecutor(max_workers=2) as pool:
        jobs = [pool.submit(compile_module, work, f"{prefix}{i}", 0, True)
                for i in range(count)]
        for job in jobs:
            job.result()


def main():
    with TemporaryDirectory(prefix="tree-twelve-") as directory:
        build_meter(directory)
        work = Path(directory)
        tables(work)
        for name, reports in (
            (FLOORS.stem, 8), ("TreeView", 2), ("Fold", 2), ("GridCode", 1), ("Fast", 17),
            ("Crossing", 1), ("Quick", 1), ("Join", 1), ("Fork", 1), ("Twelve", 1),
        ):
            compile_module(work, name, reports)
        compile_module(work, "SlipPool", 0, True)
        pieces(work, "Offers", OFFER_MODULES)
        compile_module(work, "Split12", 0, True)
        pieces(work, "G", GRID_MODULES)
        compile_module(work, "Sides12", 3, True)
        for name in ("ReadySplit12", "Compact12", "Final12"):
            compile_module(work, name, 1)
        print("Checking Final12 and dependencies", flush=True)
        run(["coqchk", "-silent", "-bytecode-compiler", "yes", "Final12"],
            cwd=work, check=True)
    print("Height six, twelve places. Checked a clean finish in 723 and excluded all shorter ones.")


if __name__ == "__main__":
    main()
