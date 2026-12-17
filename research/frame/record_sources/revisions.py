"""Claim 63b. Compare the limit and oracle conventions, replay the marker theorem."""
import argparse
import json
from pathlib import Path
from subprocess import check_output

if __package__:
    from .verify import ROOT, check_files
else:
    from verify import ROOT, check_files

NOTES = "LudovicPatey/learning", "a68fb33a4e95b1611c6c212d6b30b97a704f43f7"
SOURCES = {
    "guesses": (*NOTES, "content/turing-degrees/limit-computability.md", {
        16: "total computable function", 28: "Shoenfield's limit lemma",
        29: "if and only if", 39: r"\exists s", 191: "Putnam and by Ershov",
        244: "computably bounded"}),
    "jump": (*NOTES, "content/turing-degrees/turing-jump.md", {
        26: "relativized halting problem", 38: r"\not\leq_T"}),
    "levels": (*NOTES, "content/arithmetic-hierarchy/post-theorem.md", {
        58: "theorem[Post]", 62: r"\Delta^0_{n+1}"}),
    "notations": (*NOTES, "content/computable-ordinals/kleene-o.md", {
        15: r"1 \in", 16: "2^a", 17: r"3 \cdot 5^e", 37: "|b| < |a|"}),
    "indices": (*NOTES, "content/fundamentals/fixed-point.md", {
        140: "Fixed point theorem with parameters", 141: "total computable"}),
    "changes": ("google-deepmind/formal-papers", "6fbdced1be1cb1154052f19f5ca64052e32dc819",
                "PaperLib/Computability/TuringDegree/MindChange.lean", {
                    42: "Ershov", 71: "f (s + 1) x ≠ f s x", 462: "p 0 x = false",
                    481: "Computable b", 482: "HasMindChangeBound p b",
                    1040: "IsNCE (n + 1) D ∧ ¬ IsNCE n D", 1059: "¬ IsOmegaCE D"}),
    "boolean": ("google-deepmind/formal-papers", "6fbdced1be1cb1154052f19f5ca64052e32dc819",
                "PaperLib/Computability/TuringDegree/DeltaTwo.lean", {
                    332: "computableIn_jump_iff_exists_converges_bool",
                    333: "Z.jump.oracle", 334: "Z.oracle", 440: "IsDelta Z 2"}),
}


def sources(online=False):
    check_files(json.loads(Path(__file__).with_suffix(".json").read_text()), online, SOURCES)


def proof():
    path = ROOT / "research/frame/Revisions.lean"
    out = check_output(["lake", "env", "lean", str(path)],
                       cwd=ROOT / "monograph/checks/lean", text=True)
    checks = ["total", "transitive", "iff_marker", "final_iff", "signal_settles", "transcript"]
    expected = []
    for name in checks:
        extra = "" if name in ("final_iff", "transcript") else "Classical.choice, "
        expected.append(f"'Revisions.{name}' depends on axioms: [propext, {extra}Quot.sound]")
    if out.splitlines() != expected:
        raise ValueError("Unexpected marker assumptions " + out)
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--online", action="store_true")
    sources(parser.parse_args().online)
    print(proof(), end="")
    print("L-63b")
