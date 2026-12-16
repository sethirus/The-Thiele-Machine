"""Read the complete unmarked grid census and check every numbered path."""
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def table(side, triangular):
    # Coordinate pairs are deliberately independent of the C++ bit shifts.
    nodes = [(a, b) for a in range(side) for b in range(side)
             if not triangular or a+b < side]
    parents = {}
    for i, (a, b) in enumerate(nodes):
        if triangular:
            pred = [(a-1, b), (a-1, b+1)] if a else []
        else:
            pred = [(a-1, b), (a, b-1)]
        parents[i] = {nodes.index(x) for x in pred if x in nodes}
    return parents


def rows(small):
    for side in range(2, 5 if small else 8):
        for triangle in (False, True):
            if not triangle and side == 7:
                continue
            graph = table(side, triangle)
            extra = 5 if side == 6 and not triangle else 4
            for stock in range(side, min(len(graph), side+extra)+1):
                yield graph, stock


def independent(graph, stock):
    """Reference breadth first search for small boards without integer masks."""
    seen = {frozenset()}
    layer = list(seen)
    visit = clean = -1
    depth = 0
    goal = len(graph)-1
    while layer:
        nxt = []
        for board in layer:
            if goal in board and visit == -1:
                visit = depth
            if board == {goal}:
                clean = depth
            for site, pred in graph.items():
                if pred <= board:
                    b = board ^ {site}
                    if len(b) <= stock and b not in seen:
                        seen.add(b)
                        nxt.append(b)
        layer = nxt
        depth += 1
    return len(seen), visit, clean


def replay(graph, stock, moves, alone):
    held = set()
    for v in moves:
        if v not in graph or not graph[v] <= held:
            raise ValueError("Unsupported toggle")
        held ^= {v}
        if len(held) > stock:
            raise ValueError("Insufficient stock")
    if len(graph)-1 not in held or (alone and len(held) != 1):
        raise ValueError("Wrong endpoint")


def verify(output, small=False):
    expected = {(n, s): (count, v, c) for n, s, count, v, c in
                (map(int, line.split()) for line in (HERE / "grid_counts.txt").read_text().splitlines())}
    jobs = list(rows(small))
    if not small and len(jobs) != len(expected):
        raise ValueError("Wrong census size")
    for line, (graph, s) in zip(output.splitlines(), jobs, strict=True):
        n, stock, count, visit, clean, *path = map(int, line.split())
        if (n, stock) != (len(graph), s) or expected[n, stock] != (count, visit, clean):
            raise ValueError("Census disagrees")
        if n <= 16 and independent(graph, stock) != (count, visit, clean):
            raise ValueError("Labelled search disagrees")
        if len(path) != max(visit, 0)+max(clean, 0):
            raise ValueError("Missing moves")
        if visit >= 0:
            replay(graph, s, path[:visit], False)
        if clean >= 0:
            replay(graph, s, path[visit:], True)
    return len(jobs)


def search(small=False):
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work) / "grids"
        subprocess.run(["g++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror",
                        HERE / "grid_clock.cpp", "-o", exe], check=True)
        return subprocess.check_output([exe, *(["--small"] if small else [])], text=True)


if __name__ == "__main__":
    print(verify(search()), "complete grid searches")
