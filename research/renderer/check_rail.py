"""Compare the squared-paper construction to the camera and replay Rail.v."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from shutil import copyfile
from subprocess import run
from tempfile import TemporaryDirectory
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from research.renderer import handoff as h
from monograph.checks.ch16_reusable_drawer import incoming, advance

POSITIONS = range(-2, 3)
CARDS = (h.SCREEN, *h.SLIPS)
# Pre-projected at home, with horizontal shift per stop. Nearest first.
EDGES = {
    h.SCREEN: (-8, 8, -8, 8, 4, h.TEAL),
    h.LEFT: (-8, -2, 0, 6, 2, h.RED),
    h.RIGHT: (2, 6, -6, 0, 2, h.GOLD),
    h.HIDDEN: (-2, 2, -4, 4, 2, (45, 51, 57)),
    h.OUTSIDE: (60, 66, -4, 4, 2, h.RED),
    h.FAR_SCREEN: (-8, 8, -8, 8, 2, h.TEAL),
}


def require(ok, where):
    if not ok:
        raise ValueError(where)


def paper(scene, stop):
    edges = [EDGES[c] for c in scene]
    pixels = bytearray()
    for y in range(15, -17, -1):
        for x in range(-24, 24):
            for a, b, low, high, shift, color in edges:
                if a <= x + shift * stop < b and low <= y < high:
                    pixels.extend(color)
                    break
            else:
                pixels.extend(h.BACKGROUND)
    return bytes(pixels)


def scenes():
    frames = {}
    for scene in (*[s for n in range(6) for s in combinations(CARDS, n)], (h.FAR_SCREEN,)):
        frames[scene] = {x: paper(scene, x) for x in POSITIONS}
        for x, expected in frames[scene].items():
            require(expected == h.render(scene, x), f"pixel mismatch at {x} in {scene}")
    kept = (h.SCREEN, h.LEFT, h.RIGHT)
    minimal = [s for s in frames if len(s) <= 3 and frames[s] == frames[CARDS]]
    require(minimal == [kept] and all(len(c.pack()) == 13 for c in CARDS), "geometry handoff")
    for buttons, stops, bits in [((0,), {0}, ()), ((-1,), {-2,-1,0}, (h.LEFT,)),
                                 ((1,), {0,1,2}, (h.RIGHT,)),
                                 ((-1,1,0), set(POSITIONS), (h.LEFT,h.RIGHT))]:
        paths = h.trials(buttons)
        require(set(paths) == stops and all(len(p) == abs(x) and sum(p) == x and
                set(p) <= set(buttons) for x,p in paths.items()), "shortest trips")
        require(all(max(-2, min(2, x+d)) in stops for x in stops for d in buttons), "closure")
        pictures = set()
        for scene, views in frames.items():
            if h.SCREEN not in scene:
                continue
            decoded = (h.SCREEN,) + tuple(c for c in bits if c in scene)
            require(all(views[x] == frames[decoded][x] for x in stops), "lost future")
            pictures.add(tuple(views[x] for x in sorted(stops)))
        require(len(pictures) == 2**len(bits), "message lower bound")
    for other, counts in [((h.FAR_SCREEN,), [128,64,0,64,128]),
                          ((h.SCREEN,h.LEFT), [24,12,0,0,0]),
                          ((h.SCREEN,h.RIGHT), [0,0,0,0,12])]:
        require([h.difference(frames[(h.SCREEN,)][x], frames[other][x])
                 for x in POSITIONS] == counts, "revealed squares")


def recorder():
    # Make actual buckets of arrival triples. Do not multiply old counts.
    pred = incoming([[0,0,1],[0,1,2],[1,2,3],[2,3,4],[3,4,4]])
    for cap, goal in [(1,(11770,11825,11859,11825,11770)), (2,(41,)*5), (3,(1,)*5)]:
        counts = (0,0,1,0,0)
        for tick in range(10):
            arrivals = [[] for _ in POSITIONS]
            for x, n in enumerate(counts):
                for setting, delta in product(range(n), (-1,0,1)):
                    arrivals[max(0, min(4, x+delta))].append((x,setting,delta))
            buckets = [Counter(i//cap for i in range(len(a))) for a in arrivals]
            require(all(max(b.values(), default=0) <= cap for b in buckets), "overfull setting")
            counts_next = tuple(map(len, buckets))
            require(counts_next == tuple(advance(pred, counts, cap)), f"tick {tick+1}, cap {cap}")
            counts = counts_next
        require(counts == goal, "tenth row")


def replay():
    scenes()
    recorder()
    names = ("columns depth rounded groups exact_step optimum tenth capacity "
             "overflow lasts stays recover too_few").split()
    with TemporaryDirectory() as d:
        copyfile(Path(__file__).with_name("Rail.v"), Path(d)/"Rail.v")
        run(["coqc", "-q", "Rail.v"], cwd=d, check=True)
        (Path(d)/"Report.v").write_text("Require Rail.\n" + "".join(
            f"Print Assumptions Rail.{name}.\n" for name in names))
        report = run(["coqc", "-q", "Report.v"], cwd=d, check=True, text=True, capture_output=True)
        require(report.stdout.splitlines() == ["Closed under the global context"]*len(names),
                "rail theorem assumptions")
        run(["coqchk", "-silent", "Rail"], cwd=d, check=True)
    print("CAMERA")


if __name__ == "__main__":
    replay()
