"""Check finite cooling tests and the continuous Gaussian localization average."""
from fractions import Fraction as Q
from pathlib import Path
from subprocess import check_output

ROOT = Path(__file__).resolve().parents[2]
KEY = "X:thiele_machine_math_spec:spec:cooling-test"


def drift():
    # Unitary swap lowers the energy of a particular input while fixing u.
    u = (Q(1, 2), Q(1, 2))
    high = (0, 1)
    if u[::-1] != u or high[::-1][1] >= high[1]:
        raise ValueError("Swap check failed")
    # Both Chapter 20 labels, squared amplitudes weighted by the input.
    parts = [tuple(x * a*a/5 for x, a in zip(u, label))
             for label in ((2, 1), (1, 2))]
    if parts != [(Q(4, 10), Q(1, 10)), (Q(1, 10), Q(4, 10))] or tuple(map(sum, zip(*parts))) != u:
        raise ValueError("The average of the two labels must fix the even input")
    # One tick of a downward-biased two-state chain with up/down ratio 1/3.
    def tick(p):
        return (1-p)*Q(1, 8) + p*(1-Q(3, 8))

    if tick(u[1]) != Q(3, 8) or tick(Q(1, 4)) != Q(1, 4):
        raise ValueError("Two-level population check failed")


def tight(d):
    # A deterministic map i -> max(0,i-1) reaches equality until absorption.
    start = (Q(1, d),) * d
    finish = (1,) + (0,) * (d-1)
    def distance(x, y):
        return sum(abs(a-b) for a, b in zip(x, y))/2
    def step(v):
        return (v[0]+v[1], *v[2:], 0)
    v = start
    defect = distance(step(v), v)
    for n in range(d):
        if distance(start, finish) != n*defect + distance(v, finish):
            raise ValueError("Deadline bound lost equality")
        v = step(v)
    if v != finish:
        raise ValueError("Incorrect endpoint")


def proof():
    src = ROOT / "research/frame/Cooling.lean"
    out = check_output(["lake", "env", "lean", str(src)],
                       cwd=ROOT / "monograph/checks/lean", text=True)
    names = ("identityTest", "normal", "infinite", "limit", "finite", "averaged", "imbalance",
             "line", "three", "continuousAverage", "averagedFilter",
             "kickAverage", "kickOrders", "kickContrast", "halfKick")
    expected = []
    for name in names:
        axioms = ("propext, Quot.sound" if name == "averaged"
                  else "propext, Classical.choice, Quot.sound")
        expected.append(f"'Cooling.{name}' depends on axioms: [{axioms}]")
    if out.splitlines() != expected:
        raise ValueError("Unexpected cooling assumptions " + out)
    return out


if __name__ == "__main__":
    drift()
    for d in range(2, 33):
        tight(d)
    print(proof(), end="")
    print(KEY)
