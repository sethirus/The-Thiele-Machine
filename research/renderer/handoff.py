"""Reproduce the finite camera experiment. The optional figure uses Pillow."""

import argparse
import struct
from collections import deque
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path

WIDTH, HEIGHT, FOCAL = 48, 32, 24
BACKGROUND = (246, 241, 227)
TEAL = (36, 94, 101)
GOLD = (217, 144, 29)
RED = (167, 55, 49)


@dataclass(frozen=True)
class Card:
    name: str
    depth: int
    left: int
    right: int
    bottom: int
    top: int
    color: tuple

    def pack(self):
        # Names are for the person reading the experiment.
        return struct.pack(">5h3B", self.depth, self.left, self.right,
                           self.bottom, self.top, *self.color)


SCREEN = Card("screen", 6, -2, 2, -2, 2, TEAL)
FAR_SCREEN = Card("far screen", 12, -4, 4, -4, 4, TEAL)
LEFT = Card("left slip", 12, -4, -1, 0, 3, RED)
RIGHT = Card("right slip", 12, 1, 3, -3, 0, GOLD)
HIDDEN = Card("middle slip", 12, -1, 1, -2, 2, (45, 51, 57))
OUTSIDE = Card("offscreen slip", 12, 30, 33, -2, 2, RED)
SLIPS = (LEFT, RIGHT, HIDDEN, OUTSIDE)


def subsets(items):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def render(scene, camera):
    """Cast one ray per pixel center. Nearest card wins; input order breaks ties."""
    frame = bytearray(bytes(BACKGROUND) * (WIDTH * HEIGHT))
    for card in sorted(scene, key=lambda c: c.depth, reverse=True):
        # Project half-open card edges. Compare doubled pixel centers as integers.
        cols = [i for i in range(WIDTH)
                if 2 * FOCAL * (card.left - camera)
                <= (2 * i + 1 - WIDTH) * card.depth
                < 2 * FOCAL * (card.right - camera)]
        for j in range(HEIGHT):
            y = (HEIGHT - 2 * j - 1) * card.depth
            if 2 * FOCAL * card.bottom <= y < 2 * FOCAL * card.top:
                for i in cols:
                    offset = 3 * (j * WIDTH + i)
                    frame[offset:offset + 3] = bytes(card.color)
    return bytes(frame)


def trials(buttons):
    """Shortest button sequence to each reachable camera position on the rail."""
    paths = {0: ()}
    queue = deque([0])
    while queue:
        position = queue.popleft()
        for button in buttons:
            destination = max(-2, min(2, position + button))
            if destination not in paths:
                paths[destination] = paths[position] + (button,)
                queue.append(destination)
    return paths


def signature(scene, positions):
    return tuple(render(scene, position) for position in positions)


def difference(a, b):
    return sum(a[i:i + 3] != b[i:i + 3] for i in range(0, len(a), 3))


def first_difference(a, b, paths):
    for position, path in paths.items():
        count = difference(render(a, position), render(b, position))
        if count:
            return path, count
    return None


def figure(path):
    from PIL import Image, ImageDraw, ImageFont

    canvas = Image.new("RGB", (870, 450), "white")
    draw = ImageDraw.Draw(canvas)
    title = ImageFont.load_default(size=23)
    label = ImageFont.load_default(size=17)
    draw.text((24, 15), "What does the next camera move need?", fill="black", font=title)
    draw.text((24, 53), "One screen, with two paper slips hidden behind it at home.",
              fill="black", font=label)

    def panel(scene, position, x, y, caption):
        raw = Image.frombytes("RGB", (WIDTH, HEIGHT), render(scene, position))
        canvas.paste(raw.resize((192, 128), Image.Resampling.NEAREST), (x, y))
        draw.text((x, y + 131), caption, fill="black", font=label)

    for index, (pos, text) in enumerate([(-1, "One step left"), (0, "Home"),
                                         (1, "One step right"), (2, "Two steps right")]):
        panel((SCREEN,) + SLIPS, pos, 24 + 210 * index, 79, text)
    draw.text((24, 250), "Two different screens that occupy exactly the same pixels at home.",
              fill="black", font=label)
    for index, (screen, pos, text) in enumerate([
        (SCREEN, 0, "Near at home"), (FAR_SCREEN, 0, "Far at home"),
        (SCREEN, 1, "Near after one right"), (FAR_SCREEN, 1, "Far after one right"),
    ]):
        panel((screen,), pos, 24 + 210 * index, 278, text)
    canvas.save(path)


def run():
    family = [(SCREEN,) + subset for subset in subsets(SLIPS)]
    for name, buttons, expected in [
        ("hold", (0,), 1), ("left", (-1,), 2), ("right", (1,), 2),
        ("left/right/hold", (-1, 1, 0), 4),
    ]:
        positions = trials(buttons)
        classes = {signature(scene, positions) for scene in family}
        assert len(classes) == expected
        print(f"{name:16} {list(positions)}: {len(classes)} distinguishable finishes")

    paths = trials((-1, 1, 0))
    for a, b, expected in [
        ((SCREEN,), (FAR_SCREEN,), ((-1,), 64)),
        ((SCREEN,), (SCREEN, LEFT), ((-1,), 12)),
        ((SCREEN,), (SCREEN, RIGHT), ((1, 1), 12)),
    ]:
        witness = first_difference(a, b, paths)
        assert witness == expected, witness
        print(f"{b[-1].name}: shortest distinguishing trial {witness}")

    full = (SCREEN,) + SLIPS
    target = signature(full, paths)
    matches = [s for s in subsets(full) if signature(s, paths) == target]
    minimum = min(map(len, matches))
    assert [s for s in matches if len(s) == minimum] == [(SCREEN, LEFT, RIGHT)]
    kept = (SCREEN, LEFT, RIGHT)
    # This decoder uses two bits and the fixed card templates. Test it on every start.
    for scene in family:
        decoded = (SCREEN,) + tuple(card for card in (LEFT, RIGHT) if card in scene)
        assert signature(decoded, paths) == signature(scene, paths)
    print("Smallest matching subset:", ", ".join(card.name for card in kept))
    print("Geometry bytes:", len(b"".join(c.pack() for c in full)), "->",
          len(b"".join(c.pack() for c in kept)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--figure", type=Path, help="write a PNG of the actual RGB frames")
    args = parser.parse_args()
    run()
    if args.figure:
        figure(args.figure)
