"""Run the large sixteen-place comparisons serially and check the printed tables."""
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
BOOK = HERE.parents[2] / "monograph/sharing.tex"


def compare(report, label, text):
    """Require a complete successful check and every subgroup, including ties."""
    lines = report.splitlines()
    if len(lines) != 15 or lines[-2] != "checked cards, offers and conflicts":
        raise ValueError("incomplete audit")
    counts = []
    for h, line in enumerate(lines[:5], 1):
        fields = line.split()
        if fields[::2] != ["height", "cells", "cards", "arcs"] or int(fields[1]) != h:
            raise ValueError(line)
        counts.append(tuple(map(int, fields[3::2])))
    for h, (cells, cards, arcs) in enumerate(counts, 1):
        if f"{h} & {cells:,} & {cards:,} & {arcs:,}" not in text:
            raise ValueError(f"missing height {h} counts")
    offers = int(lines[5].split()[-1])
    if lines[5] != f"retained offers {offers}" or f"{offers:,} surviving offers" not in text:
        raise ValueError(lines[5])
    bills = [int(line.split()[-1]) for line in lines[6:13]]
    if lines[6:13] != [f"load {i} {v}" for i, v in enumerate(bills, 1)]:
        raise ValueError("missing load")
    if label + "&" + "&".join(map(str, bills)) not in text.splitlines():
        raise ValueError(f"{label} table disagrees")
    if lines[-1] != f"lower {min(bills)}" or min(bills) > 511:
        raise ValueError(lines[-1])
    if label == "ten peaks" and min(bills) != 511:
        raise ValueError("ten-peak bound does not meet the numbered walk")
    return min(bills)


def main():
    text = BOOK.read_text().split(r"\paragraph{Can we answer one question before the other?}")[1]
    with tempfile.TemporaryDirectory() as d:
        solver = Path(d) / "clock"
        subprocess.run(["g++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror",
                        HERE / "slot_bound.cpp", "-o", solver], check=True)
        for width, label, mode in [(8, "eight peaks", "--audit"),
                                   (9, "nine peaks", "--audit"),
                                   (9, "split cards", "--audit-refined"),
                                   (10, "ten peaks", "--audit-ten")]:
            report = subprocess.check_output([solver, "6", "16", str(width), mode],
                                             text=True, stderr=subprocess.STDOUT)
            print(report, end="", flush=True)
            compare(report, label, text)


if __name__ == "__main__":
    main()
