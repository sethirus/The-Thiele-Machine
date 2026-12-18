"""Split the Lean replays between the Python job and the Lean job.

The Python CI job has no Lean. The book's Lean job builds the pinned
Mathlib. Loaded with ``-p scripts.pytest_lean_split``:

  --separate-lean  run every test except those in LEAN_TESTS
  --lean-job       run only the tests in LEAN_TESTS

Both refuse to run unless every entry of LEAN_TESTS is collected, so a
renamed or deleted test cannot drop out of both jobs. Both jobs also run
with --require-passes, so nothing here can turn a failure or a skip into
a pass.
"""
import pytest

LEAN_TESTS = (
    "tests/test_machine.py",
    "tests/test_kept.py",
    "tests/test_one_press.py",
    "tests/test_thesis_consequences.py::test_lean_replay_and_changes",
)


def is_lean(nodeid):
    return any(nodeid == name or nodeid.startswith(name + "::") for name in LEAN_TESTS)


def pytest_addoption(parser):
    parser.addoption("--separate-lean", action="store_true",
                     help="Leave out the tests in LEAN_TESTS; the Lean job runs them.")
    parser.addoption("--lean-job", action="store_true",
                     help="Run only the tests in LEAN_TESTS.")


def pytest_collection_modifyitems(config, items):
    separate = config.getoption("--separate-lean")
    only = config.getoption("--lean-job")
    if separate and only:
        raise pytest.UsageError("--separate-lean and --lean-job exclude each other")
    if not (separate or only):
        return
    lean = [item for item in items if is_lean(item.nodeid)]
    missing = [name for name in LEAN_TESTS
               if not any(item.nodeid == name or item.nodeid.startswith(name + "::")
                          for item in lean)]
    if missing:
        raise pytest.UsageError(f"Lean tests not collected: {missing}")
    items[:] = lean if only else [item for item in items if not is_lean(item.nodeid)]
