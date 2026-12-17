"""Different histories meeting, a fixed label and a forgotten label."""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
from subprocess import check_output

if __package__:
    from .verify import ROOT
else:
    from verify import ROOT

ARCHIVE = "psu13/arxiv-psu"
REV = "639173e5b21dcfd287bc2190ff1ffa38a3dcd575"
SOURCES = {
    "dome": ("1803.06824/randomNumbers_10.tex", {
        67: "Nicolas Gisin", 84: "Norton's dome", 233: "jdnorton/Goodies/Dome"}),
    "measurement": ("1601.02598/time-symmetric-collapse.tex", {
        54: "Ovidiu Cristinel Stoica", 114: "probability to find it elsewhere vanishes",
        128: "unitary evolution is not broken"}),
    "weight": ("quant-ph-0603027/bmgrw.tex", {
        5: "Ghirardi--Rimini--Weber Theory", 67: "opposite resolutions",
        175: r"e^{-\frac{( \widehat{Q}_i-x)^2}", 188: "random center",
        207: r"{\Lambda_{i} (x)^{1/2}\psi}/{\| \Lambda_{i} (x)^{1/2} \psi \|}"}),
    "evaporation": ("hep-th-0507171/hep-th-0507171.tex", {
        120: "S.W.Hawking", 131: "only in asymptotically AdS spacetimes",
        147: r"would carry no information \cite{Stephen2}",
        231: "bet John Preskill that information was lost",
        260: "Phys. Rev. D14, 2460 (1976)"}),
}


def passages(name, raw):
    path, expected = SOURCES[name]
    rows = raw.decode().splitlines()
    for n, fragment in expected.items():
        if fragment not in rows[n-1]:
            raise ValueError(f"Missing {name} passage at {n}")
    if name == "evaporation" and "unitary and information preserving" not in rows[130]:
        raise ValueError("Missing later conclusion")
    return dict(link=f"https://github.com/{ARCHIVE}/blob/{REV}/{path}",
                sha256=sha256(raw).hexdigest(), lines={str(k): v for k, v in expected.items()})


def sources(online=False):
    data = json.loads(Path(__file__).with_suffix(".json").read_text())
    if data.keys() != SOURCES.keys():
        raise ValueError("Incomplete source set")
    for name, (path, required) in SOURCES.items():
        item = data[name]
        if (item["lines"] != {str(k): v for k, v in required.items()}
                or len(bytes.fromhex(item["sha256"])) != 32
                or item["link"] != f"https://github.com/{ARCHIVE}/blob/{REV}/{path}"):
            raise ValueError(f"Recheck {name}")
        if online:
            raw = check_output(["gh", "api", f"repos/{ARCHIVE}/contents/{path}?ref={REV}",
                                "-H", "Accept: application/vnd.github.raw+json"])
            if passages(name, raw) != item:
                raise ValueError(f"Text differs for {name}")


def example():
    # Entries are numerators over sqrt(5) for both masks and inputs.
    w, b = (2, 1), (1, 2)
    if any(x*x+y*y != 5 for x, y in zip(w, b)) or w[0]*b[1] == w[1]*b[0]:
        raise ValueError("Invalid weights")
    for u, v in ((w, b), (b, w)):
        if sum(x*x for x in u) != 5:
            raise ValueError("Invalid state")
        out = tuple(Fraction(x*y, 5) for x, y in zip(u, v))
        if out != (Fraction(2, 5),)*2 or sum(x*x for x in out) != Fraction(8, 25):
            raise ValueError("Check outcome and probability")


def proof():
    out = check_output(["lake", "env", "lean", str(ROOT / "research/frame/Outcome.lean")],
                       cwd=ROOT / "monograph/checks/lean", text=True)
    expected = [f"'Outcome.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for name in ("cancel", "gaussian", "hidden", "projection")]
    if out.splitlines() != expected:
        raise ValueError("Unexpected outcome assumptions " + out)
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--online", action="store_true")
    sources(parser.parse_args().online)
    example()
    print(proof(), end="")
    print("X:thiele_machine_math_spec:spec:outcome-label")
    print("L-85")
