"""Build the height-six ten-place proof from sources in a fresh directory."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from shutil import copyfile
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

if __package__:
    from .certification import build_meter
else:
    from certification import build_meter

if __package__:
    from .large_sides import generate, PARTS
else:
    from large_sides import generate, PARTS

HERE = Path(__file__).resolve().parent
FLOORS = HERE.parents[3] / "monograph/checks/ch22_tree_floors.v"


def compile_module(work, name, reports, generated=False):
    src = work / (name + ".v")
    if not generated:
        copyfile(FLOORS if name == FLOORS.stem else HERE / src.name, src)
    print("Checking", name, flush=True)
    out = run(["coqc", "-q", "-noglob", src.name], cwd=work, check=True,
              text=True, stdout=PIPE).stdout
    if out.splitlines() != ["Closed under the global context"] * reports:
        raise RuntimeError(f"Unexpected assumptions in {name}\n{out}")
    return name


def ten(work):
    generate(work, 10)
    modules = []
    for name, reports in (
        (FLOORS.stem, 8), ("TreeView", 2), ("Fold", 2), ("Fast", 17),
        ("Crossing", 1), ("Quick", 1), ("Join", 1), ("Five", 1),
        ("Fork", 1), ("Both", 2),
    ):
        modules.append(compile_module(work, name, reports))
    with ThreadPoolExecutor(max_workers=2) as pool:
        jobs = [pool.submit(compile_module, work, f"G{i}", 0, True)
                for i in range(PARTS[10])]
        modules.extend(job.result() for job in jobs)
        modules.append(compile_module(work, "Sides10", 1, True))
        modules.append(compile_module(work, "Slips10", 0, True))
        jobs = [pool.submit(compile_module, work, name, 1)
                for name in ("Ready10", "Branch10", "Bills10")]
        modules.extend(job.result() for job in jobs)
    modules.append(compile_module(work, "Short10", 1))
    return modules


def main():
    with TemporaryDirectory(prefix="tree-ten-") as directory:
        build_meter(directory)
        work = Path(directory)
        modules = ten(work)
        print("Checking all modules and dependencies", flush=True)
        run(["coqchk", "-bytecode-compiler", "yes", "-silent", *modules],
            cwd=work, check=True)
        print("Height six, ten slots. First visit 402. Clean finish 1001.")


if __name__ == "__main__":
    main()
