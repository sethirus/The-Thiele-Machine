"""The lake patch notice is the only stderr line a Lean replay drops."""
import sys

from research.frame.lean_output import PATCH_NOTICE, lean_run

REPORT = "'Kept.member' depends on axioms: [propext, Classical.choice, Quot.sound]"


def emit(out, err, code=0):
    script = f"import sys; sys.stdout.write({out + chr(10)!r}); sys.stderr.write({err!r}); sys.exit({code})"
    return lean_run([sys.executable, "-c", script])


def test_the_notice_alone_is_dropped():
    done = emit(REPORT, PATCH_NOTICE + "\n")
    assert done.returncode == 0 and done.stdout.splitlines() == [REPORT]


def test_any_other_diagnostic_reaches_the_report():
    for err in ("warning: unexpected\n", PATCH_NOTICE + "\nwarning: unexpected\n",
                PATCH_NOTICE + "\n" + PATCH_NOTICE + "\n",
                PATCH_NOTICE.replace("quantumInfo", "otherPackage") + "\n"):
        assert emit(REPORT, err).stdout.splitlines() != [REPORT]


def test_the_notice_cannot_hide_a_failure():
    assert emit(REPORT, PATCH_NOTICE + "\n", code=1).returncode == 1
