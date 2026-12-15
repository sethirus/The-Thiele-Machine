"""One fresh Lean run for the questions behind observable pictures."""
from pathlib import Path
import os
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / "monograph/checks/lean"
SPEC = "X:thiele_machine_math_spec:"
CLAIMS = {
    SPEC + name: proofs.split() for name, proofs in {
        "remark-after-def:thiele": "free smallest checklist write_toll no_refund",
        "spec:projection-account": (
            "intrinsic history rise undefined ambiguous entering outside refill wipe distinct_words"
        ),
        "the-same-input-output-function-with-and-without-a-check": "sorter all_pairs same_answer seven",
        "remark-after-spec:hold-off": "domain restricted",
        "remark-after-spec:reader": "existence unprintable clash transcript",
        "remark-after-spec:album": "adaptive",
        "spec:window-not-claimed": "full parity two truthful clash",
        "spec:sheets": "count room lower attainable false_check",
        "remark-after-spec:sheets": "count copy posted wipe outside",
        "spec:check-merge": "three",
        "remark-after-spec:editions": "ever file_box append_bit failure arrival never_finite",
        "spec:chain": "chain finite_page",
        "spec:diagonal": "diagonal",
        "spec:orbits": "orbits",
        "spec:realization": "existence realization",
    }.items()
}
NONE = set(("clash adaptive truthful orbits append_bit intrinsic ambiguous outside refill "
            "restricted checklist two arrival failure write_toll").split())
PROP = set("transcript three ever posted undefined rise".split())
QUOT = set("same_answer attainable copy file_box false_check".split())


def expected(name):
    if name in NONE:
        return f"'Windows.{name}' does not depend on any axioms"
    axioms = ("propext" if name in PROP else "propext, Quot.sound" if name in QUOT
              else "propext, Classical.choice, Quot.sound")
    return f"'Windows.{name}' depends on axioms: [{axioms}]"


def verify(output):
    # Require the entire set including auxiliary lemmas. Warnings, repeats
    # and additional axioms all change the expected multiset.
    required = {name for names in CLAIMS.values() for name in names}
    if sorted(output.splitlines()) != sorted(map(expected, required)):
        raise ValueError("Incomplete or unexpected Lean reports for Windows\n" + output)
    return list(CLAIMS)


def replay():
    with TemporaryDirectory(prefix="windows-") as tmp:
        src = Path(tmp) / "Windows.lean"
        src.write_bytes((HERE / src.name).read_bytes())
        out = subprocess.check_output(
            ["lake", "env", "lean", "--root", tmp, str(src)],
            cwd=LEAN, env=dict(os.environ, LEAN_PATH=tmp), text=True,
        )
        return verify(out)


if __name__ == "__main__":
    print(*replay(), sep="\n")
