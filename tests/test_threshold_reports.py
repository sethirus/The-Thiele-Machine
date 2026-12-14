"""Independently check the drop merge and guard a failed pruning rule."""
from pathlib import Path
import subprocess
import sys

TOOLS = Path(__file__).resolve().parents[1] / "research/uncomputation/tree_clock_tools"
SOURCE = TOOLS / "thresholds/reports.cpp"


def table(source, tmp_path):
    exe = tmp_path / "thresholds"
    subprocess.run(["g++", "-O2", "-std=c++17", str(source), "-o", str(exe)], check=True)
    rows = subprocess.check_output([str(exe)], text=True)
    return [tuple(map(int, line.split())) for line in rows.splitlines()]


def test_two_independent_recursions(tmp_path):
    result = table(SOURCE, tmp_path)
    assert result == list(zip(range(1, 10), (3, 4, 6, 8, 13, 18, 26, 36, 52),
                              (3, 5, 7, 9, 13, 19, 27, 37, 53)))
    # The existing list algorithm uses explicit matching paths for pruning.
    lines = subprocess.check_output([sys.executable, "thr4.py", "5", "13"],
                                    cwd=TOOLS, text=True).splitlines()
    assert result[:5] == [tuple(int(row.split()[j]) for j in (0, 2, 4)) for row in lines]


def test_dropping_the_terminal_condition_breaks_the_count(tmp_path):
    # Reproduce the discarded shortcut only in the temporary copy.
    guard = "if (permanent() != other.permanent()) return false;"
    original = SOURCE.read_text()
    assert original.count(guard) == 1
    mutant = tmp_path / "merged.cpp"
    mutant.write_text(original.replace(guard, "").replace("heights = 9", "heights = 3"))
    assert table(mutant, tmp_path)[-1] == (3, 7, 8)
