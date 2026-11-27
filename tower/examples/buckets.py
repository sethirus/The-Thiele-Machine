"""A cup on a bucket against a table keyed by content.

The job: a set of many-sided shapes on a sheet. Each frame every shape is slid and turned (so every number in it changes),
and now and then one is dented. Two things are wanted every frame for every shape:
  simple   no edge of it crosses another edge (the dear check: every edge against every other)
  area     how much sheet it covers
Sliding and turning change neither. A dent can change both.

Four ways to run it:
  as written       check and measure every shape every frame
  memo by content  the same, behind a table keyed by the shape's exact numbers
  cup on a bucket  each shape's two facts are points keyed by the shape's bucket ("the same shape, slid and turned").
                   A move that claims to keep the bucket hands over the turn and the slide; a guard checks that the new
                   numbers really are the old ones turned and slid. If so the cups stay up. If not, they come down.
  ... with a lying move: a dent that claims to be a slide. Run once believing bare claims, once with the guard.
"""
import hashlib, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
from engine import Engine  # noqa: E402

SIDES = int(os.environ.get("SIDES", "500")); SHAPES = int(os.environ.get("SHAPES", "20")); FRAMES = int(os.environ.get("FRAMES", "30"))
RUNS = {"simple": 0, "area": 0, "guard": 0}


def star(i):
    t = np.linspace(0, 2 * np.pi, SIDES, endpoint=False)
    r = 1.0 + 0.3 * np.sin((3 + i % 5) * t)
    return np.stack([r * np.cos(t), r * np.sin(t)], axis=1)


def simple(P):
    RUNS["simple"] += 1
    A = P; B = np.roll(P, -1, axis=0); n = len(P); AB = B - A
    def cross(u, v): return u[..., 0] * v[..., 1] - u[..., 1] * v[..., 0]
    d1 = cross(AB[:, None, :], A[None, :, :] - A[:, None, :])
    d2 = cross(AB[:, None, :], B[None, :, :] - A[:, None, :])
    hit = (d1 * d2 < 0) & (d1.T * d2.T < 0)
    i, j = np.indices((n, n)); gap = np.abs(i - j)
    hit &= (gap > 1) & (gap < n - 1)
    return not bool(hit.any())


def area(P):
    RUNS["area"] += 1
    x, y = P[:, 0], P[:, 1]
    return float(abs(np.dot(x, np.roll(y, -1)) - np.dot(y, np.roll(x, -1))) / 2)


def turned_and_slid(R, t):
    """The guard: are the new numbers the old ones turned by R and slid by t? Cheap: one pass over the shape."""
    def guard(old, new):
        RUNS["guard"] += 1
        proper = np.allclose(R @ R.T, np.eye(2), atol=1e-12) and abs(np.linalg.det(R) - 1) < 1e-12
        return bool(proper and old.shape == new.shape and np.allclose(old @ R.T + t, new, atol=1e-9))
    return guard


def script(lie_at=None):
    """Per frame, per shape: (new numbers, R, t, kind). kind is 'rigid', 'dent' (declared as such) or 'lie'."""
    rng = np.random.default_rng(7)
    shapes = [star(i) for i in range(SHAPES)]
    frames = []
    for f in range(FRAMES):
        row = []
        for i in range(SHAPES):
            a = rng.uniform(0, 2 * np.pi); R = np.array([[np.cos(a), -np.sin(a)], [np.sin(a), np.cos(a)]]); t = rng.uniform(-5, 5, 2)
            kind = "rigid"
            if f > 0 and f % 10 == 0 and i == f // 10:        # an honest dent: two neighbouring corners swapped
                kind = "dent"
            if lie_at is not None and f == lie_at and i == 3:  # a dent that will claim to be a turn and a slide
                kind = "lie"
            if kind == "rigid":
                shapes[i] = shapes[i] @ R.T + t
            else:
                P = shapes[i].copy(); P[[40, 41]] = P[[41, 40]]; shapes[i] = P
                R = np.eye(2); t = np.zeros(2)
            row.append((shapes[i].copy(), R, t, kind))
        frames.append(row)
    return [star(i) for i in range(SHAPES)], frames


def answer(facts):
    return (sum(1 for s, _ in facts if s), round(sum(a for _, a in facts), 6))


def as_written(first, frames):
    return [answer([(simple(P), area(P)) for P, _, _, _ in row]) for row in frames]


def memo_by_content(first, frames):
    table = {}
    def look(fn, P):
        key = (fn.__name__, hashlib.sha256(P.tobytes()).hexdigest())
        if key not in table: table[key] = fn(P)
        return table[key]
    return [answer([(look(simple, P), look(area, P)) for P, _, _, _ in row]) for row in frames]


def cup_on_a_bucket(first, frames, trust=False, guarded=True):
    e = Engine(trust_claims=trust)
    for i, P in enumerate(first):
        e.input("shape %d" % i, P)
        e.point("simple %d" % i, 0, ["shape %d" % i], bucket="turned and slid", check=lambda P: (True, simple(P)))
        e.point("area %d" % i, 1, ["simple %d" % i, "shape %d" % i], bucket="turned and slid", check=lambda s, P: (True, area(P)))
    e.point("answer", 2, ["simple %d" % i for i in range(SHAPES)] + ["area %d" % i for i in range(SHAPES)],
            check=lambda *v: (True, answer(list(zip(v[:SHAPES], v[SHAPES:])))))
    out = []
    for row in frames:
        for i, (P, R, t, kind) in enumerate(row):
            if kind == "dent":
                e.write("shape %d" % i, P)                         # says what it is: no claim
            else:                                                  # 'rigid', and the liar, both claim the bucket
                e.move("shape %d" % i, P, keeps={"turned and slid": turned_and_slid(R, t) if guarded else None})
        out.append(e.settle("answer").value)
    return out, e


def timed(fn, *args, **kw):
    for k in RUNS: RUNS[k] = 0
    t = time.perf_counter(); got = fn(*args, **kw); dt = time.perf_counter() - t
    return got, 1000 * dt / FRAMES, dict(RUNS)


def main():
    print("%d shapes of %d sides, %d frames; every frame every shape is slid and turned; three honest dents on the way" % (SHAPES, SIDES, FRAMES))
    first, frames = script()
    truth, ms0, r0 = timed(as_written, first, frames)
    got1, ms1, r1 = timed(memo_by_content, first, frames)
    (got2, e2), ms2, r2 = timed(cup_on_a_bucket, first, frames)
    for label, ms, r, got in (("as written", ms0, r0, truth), ("memo keyed by content", ms1, r1, got1), ("cup on a bucket, guarded", ms2, r2, got2)):
        wrong = sum(1 for a, b in zip(got, truth) if a != b)
        print("  %-28s %8.1f ms a frame   dear checks run %4d   guards run %4d   wrong frames %d of %d" % (label, ms, r["simple"], r["guard"], wrong, FRAMES))
    print("  the engine's bill:\n   " + e2.bill_text().replace("\n", "\n   "))
    print("\nwith one lying move at frame 12 (a dent on shape 3 that claims to be a turn and a slide):")
    first, frames = script(lie_at=12)
    truth, _, _ = timed(as_written, first, frames)
    for label, kw in (("believing bare claims", dict(trust=True, guarded=False)), ("with the guard", dict(trust=False, guarded=True))):
        (got, _), ms, r = timed(cup_on_a_bucket, first, frames, **kw)
        wrong = sum(1 for a, b in zip(got, truth) if a != b)
        print("  %-28s %8.1f ms a frame   dear checks run %4d   wrong frames %d of %d" % (label, ms, r["simple"], wrong, FRAMES))


if __name__ == "__main__":
    main()
