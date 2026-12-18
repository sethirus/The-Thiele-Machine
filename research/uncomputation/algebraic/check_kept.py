"""Compile Kept.lean and confirm what its five results rest on.

Kept.lean builds the three-bit tree program and the two-bit chain program
as machines with a kept record. This check compiles the machine's
definition, both programs and Kept.lean from source, then compares the
axioms each result reports. A changed copy of Kept.lean can be compiled in
place of the file, so the tests can confirm that weakened sources fail.
"""
import os
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
LEAN = ROOT / "monograph/checks/lean"
FRAME = ROOT / "research/frame"
IMPORTS = ((FRAME, "Machine"), (HERE, "Calls"), (HERE, "chains.BinaryChain"))
REPORTS = [f"'Kept.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
           for name in ("keep_merges", "free_moves_lose_nothing", "member", "chain", "tree")]
STATED = (
    "    | none => 1",
    "  read := Prod.snd",
    "    X.Member (fun u => u = (s, false)) ∧\n    (∀ g, Function.Injective (BinaryChain.step f x g)) ∧\n"
    "    ∃ tr, X.total tr = 1 ∧ X.read (X.run tr (s, false)) = true := by",
    "    X.Member (fun u => u = (s, false)) ∧\n    (∀ o : Op, Function.Injective o.act) ∧\n"
    "    ∃ tr, X.total tr = 1 ∧ X.read (X.run tr (s, false)) = true := by",
    "      (fun b => b == BinaryChain.add false (BinaryChain.value f x is) s)",
    "    let X := machine Op.act (fun b => b == (s.1 ^^ value t, s.2))",
)
BANNED = ("sorry", "axiom ", "admit", "unsafe", "native_decide", "opaque ", "implemented_by")


def source():
    return (HERE / "Kept.lean").read_text(encoding="utf-8")


def stated(text):
    for word in BANNED:
        if word in text:
            raise ValueError(f"Kept.lean contains {word.strip()}")
    for piece in STATED:
        if text.count(piece) != 1:
            raise ValueError(f"Kept.lean no longer states: {piece}")


def lean(tmp, root, module, text=None):
    """Compile one module into tmp and return what it prints."""
    out = Path(tmp) / (module.replace(".", "/") + ".olean")
    out.parent.mkdir(parents=True, exist_ok=True)
    path = root / (module.replace(".", "/") + ".lean")
    if text is not None:
        path = Path(tmp) / "changed" / path.name
        path.parent.mkdir(exist_ok=True)
        path.write_text(text, encoding="utf-8")
        root = path.parent
    done = subprocess.run(["lake", "env", "lean", "--root", str(root), "-o", str(out), str(path)],
                          cwd=LEAN, env=dict(os.environ, LEAN_PATH=str(tmp)),
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if done.returncode:
        raise RuntimeError(f"{module} did not compile:\n{done.stdout[-3000:]}")
    return done.stdout


def prepare(tmp):
    for root, module in IMPORTS:
        lean(tmp, root, module)


def check(tmp, text=None):
    """Compile Kept.lean, or a changed copy of it, against the prepared imports."""
    printed = lean(tmp, HERE, "Kept", text).splitlines()
    if printed != REPORTS:
        raise ValueError("Unexpected reports:\n" + "\n".join(printed))


def main():
    stated(source())
    with TemporaryDirectory(prefix="kept-") as tmp:
        prepare(tmp)
        check(tmp)
    print("Kept: both programs are members; five results on the standard axioms only.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
