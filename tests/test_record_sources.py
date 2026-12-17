import json

import pytest

from research.frame.record_sources import verify


def record():
    return json.loads((verify.HERE / "passages.json").read_text())


def test_record():
    verify.validate(record())
    verify.cases()


@pytest.mark.parametrize("change", ["absent", "line", "mirror", "revision"])
def test_source_mutation(change):
    data = record()
    if change == "absent":
        del data["identity.rs"]
    elif change == "line":
        data["handlers.go"]["lines"]["501"] = "return"
    elif change == "mirror":
        data["rfc9162.2"]["sha256"] = "ab" * 32
    else:
        data["pow.cpp"]["link"] += "x"
    with pytest.raises(ValueError):
        verify.validate(data)


def test_unquoted_change_fails_full_check(monkeypatch):
    data = record()
    lines = [""] * 153
    for n, line in data["pow.cpp"]["lines"].items():
        lines[int(n)-1] = line
    monkeypatch.setattr(verify, "check_output", lambda args: "\n".join(lines).encode())
    with pytest.raises(ValueError, match="Full text differs for pow.cpp"):
        verify.validate(data, online=True)
