import json

import pytest

from research.frame.record_sources import deeds


def record():
    return json.loads((deeds.HERE / "deeds.json").read_text())


def test_deeds():
    deeds.check(record())


@pytest.mark.parametrize("source,line,word", [
    ("46415.xml", "191", "Six pence"),
    ("46415.xml", "377", "untill"),
    ("27320.md", "3", "minute"),
    ("27361.md", "3", "additional"),
    ("27361.md", "21", "exempted"),
])
def test_reject_changed_deed_scope(source, line, word):
    data = record()
    text = data[source]["lines"]
    text[line] = text[line].replace(word, "")
    with pytest.raises(ValueError):
        deeds.check(data)
