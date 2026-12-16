"""Replay both h=6, S=17 relaxations, including the reverse comparisons."""
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CASES = {
    8: ("--audit", 508343, 6674838, 191935069),
    9: ("--audit-refined", 1037421, 13981722, 249093264),
}


def compare(width, report):
    _, cards, arcs, offers = CASES[width]
    bills = [659, 597, 541, 491, 479, 479, 479, 479]
    expected = [
        "height 1 cells 6 cards 6 arcs 10",
        "height 2 cells 42 cards 36 arcs 108",
        "height 3 cells 1332 cards 365 arcs 1654",
        "height 4 cells 119880 cards 13437 arcs 108036",
        f"height 5 cells 106952355 cards {cards} arcs {arcs}",
        f"retained offers {offers}",
        *(f"load {i} {v}" for i, v in enumerate(bills, 1)),
        "checked cards, offers and conflicts",
        f"lower {min(bills)}",
    ]
    if report.splitlines() != expected:
        raise ValueError(f"unexpected {width}-peak audit\n{report}")
    return min(bills)


def main():
    with tempfile.TemporaryDirectory() as d:
        exe = Path(d) / "clock"
        subprocess.run(["g++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
                        HERE / "slot_bound.cpp", "-o", exe], check=True)
        for width, (flag, *_) in CASES.items():
            report = subprocess.check_output([exe, "6", "17", str(width), flag],
                                             stderr=subprocess.STDOUT, text=True)
            print(report, end="", flush=True)
            compare(width, report)


if __name__ == "__main__":
    main()
