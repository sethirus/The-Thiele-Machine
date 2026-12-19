"""Fast checks of the Chapter 20 heat comparison; the full rerun is in check_heat.py."""
import copy
import json
from pathlib import Path
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "research/papers"))
import check_heat  # noqa: E402

TEXT = check_heat.BOOK.read_text()
TABLE = check_heat.printed_table(TEXT)


def report(rows, fit, step):
    """A run report shaped like bead_erasure_sim.py's output."""
    out = []
    for tau, success, heat, work in rows:
        out.append({"tau": tau, "dt": step, "trajectories": 3000,
                    "success": {"mean": success},
                    "heat_success": {"mean": heat, "standard_error": 0.023},
                    "work_success": {"mean": work, "standard_error": 0.011}})
    return {"status": "completed", "rows": out,
            "fits": {"heat_success": {"intercept": fit[0], "sampling_standard_errors": [fit[1], 0.1]}}}


def test_book_figures_read_and_agree():
    assert [row[0] for row in TABLE] == [2, 5, 10, 20, 40, 80]
    check_heat.prose(TEXT)
    check_heat.arithmetic()


def test_matching_reports_pass():
    check_heat.compare(TABLE, report(TABLE, (0.674, 0.015), 5e-4), report(TABLE, (0.732, 0.016), 2.5e-4))


@pytest.mark.parametrize("change", ["row", "error", "fit", "paths"])
def test_a_changed_figure_is_rejected(change):
    coarse = report(TABLE, (0.674, 0.015), 5e-4)
    fine = report(TABLE, (0.732, 0.016), 2.5e-4)
    if change == "row":
        coarse["rows"][3]["heat_success"]["mean"] = 0.831
    elif change == "error":
        coarse["rows"][-1]["work_success"]["standard_error"] = 0.012
    elif change == "fit":
        fine["fits"]["heat_success"]["intercept"] = 0.733
    else:
        coarse["rows"][-1]["trajectories"] = 2999
    with pytest.raises(ValueError):
        check_heat.compare(TABLE, coarse, fine)


def test_a_missing_sentence_is_rejected():
    with pytest.raises(ValueError):
        check_heat.prose(TEXT.replace("(0.732\\pm0.016)kT", "(0.732\\pm0.017)kT"))


def test_a_changed_table_is_read_as_changed():
    changed = TEXT.replace("80 & 0.869 & 0.693 & 0.719", "80 & 0.869 & 0.694 & 0.719")
    assert check_heat.printed_table(changed)[-1] == (80, 0.869, 0.694, 0.719)
    with pytest.raises(ValueError):
        check_heat.compare(check_heat.printed_table(changed),
                           report(TABLE, (0.674, 0.015), 5e-4), report(TABLE, (0.732, 0.016), 2.5e-4))
