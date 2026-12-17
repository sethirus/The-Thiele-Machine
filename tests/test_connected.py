import copy

import pytest

from research.frame import check_connected as check

REPORT = "\n".join(f"{name}: [{', '.join(used)}]" for name, used in check.record()["results"].items())


def asked():
    return check.heads((check.HERE / "Connected.lean").read_text(encoding="utf-8"))


def test_record_matches_the_headline_list():
    data = check.record()
    check.compare(data, check.parse(REPORT), asked())
    assert check.main(["--record"]) == 0
    # The lifetime theorem rests on the shared theorem. The linear ceiling does not.
    assert "TwoBudgets.logarithmic" in data["results"]["Lifetime.sealed"]
    assert data["results"]["SealedMemory.sealed_memory"] == []
    assert check.order("Connected", [])[-1] == "Connected"
    assert "advance.Kept" in check.order("Connected", [])


@pytest.mark.parametrize("change", ["lost", "gained", "missing", "extra", "alone", "unplaced", "line", "twice"])
def test_changes_fail(change):
    data, report, names = copy.deepcopy(check.record()), REPORT, asked()
    if change == "lost":
        report = report.replace("Lifetime.sealed: [TwoBudgets.logarithmic, ", "Lifetime.sealed: [")
    elif change == "gained":
        report = report.replace("SealedMemory.sealed_memory: []", "SealedMemory.sealed_memory: [TwoBudgets.tilt]")
    elif change == "missing":
        report = "\n".join(row for row in report.splitlines() if not row.startswith("Refill.paid"))
    elif change == "extra":
        names = names + ["Refill.new"]
    elif change == "alone":
        data["stands_alone"].append("Alarm.clock")
    elif change == "unplaced":
        data["must_use"]["TwoBudgets.logarithmic"].remove("Refill.paid")
    elif change == "line":
        report += "\nwarning: something else"
    else:
        report += "\nAlarm.bill: []"
    with pytest.raises(ValueError):
        check.compare(data, check.parse(report), names)
