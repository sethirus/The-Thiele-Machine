from fractions import Fraction as F
import io
import tarfile

import pytest

from research.papers.reviews.collapse_models import verify


def claim(data, name):
    return next(entry for entry in data["claims"] if entry["id"] == name)


def statement(data, source, name):
    return next(entry for entry in data["sources"][source]["statements"] if entry["id"] == name)


def rewritten(data, forward):
    """The three texts with every listed replacement applied, or taken back."""
    text = verify.texts()
    for entry in data["claims"]:
        if "replacement" not in entry:
            continue
        if entry["where"] == "sources-entry":
            text["book"] = text["book"].replace(entry["marker"], "")
            if forward:
                text["book"] += "\n" + entry["replacement"] + "\n"
            continue
        old, new = entry["text"], entry["replacement"]
        if not forward:
            old, new = new, old
        for name in ("map", "book"):
            text[name] = text[name].replace(old, new)
    return text


def test_review():
    data = verify.validate(verify.record())
    verify.cases()
    waiting = verify.status(data)
    assert set(waiting) == set(verify.KEYS)
    assert waiting[verify.REMARK] == []
    proposed = {entry["id"] for entry in data["claims"] if "replacement" in entry}
    assert all(set(names) <= proposed for names in waiting.values())


def test_printed_text_lists_its_corrections():
    data = verify.record()
    waiting = verify.status(data, rewritten(data, forward=False))
    assert waiting == {verify.ROW_A: ["a4", "a5", "a6"], verify.ROW_B: ["b4", "b8", "b5"], verify.REMARK: []}


def test_corrected_text_settles_every_row():
    data = verify.record()
    assert verify.status(data, rewritten(data, forward=True)) == {key: [] for key in verify.KEYS}


def test_models_separate():
    hop, mass, corr = verify.ring()
    assert verify.fixes(verify.double_commutator(hop, mass, corr, F(1)), verify.eye(4))
    assert verify.fixes(verify.grw(), verify.eye(5))
    assert verify.fixes(verify.ladder(2, 0, 3), verify.eye(5))
    assert not verify.fixes(verify.ladder(2, 1, 3), verify.eye(5))
    assert verify.fixes(verify.ladder(2, 1, 3), verify.gibbs(2, 1, 3))
    assert not verify.fixes(verify.ladder(2, 1, 3), verify.gibbs(2, 1, 3, power=6))


@pytest.mark.parametrize("change", [
    "absent", "digest", "line", "fragment", "version", "verdict", "unqualified",
    "replacement", "evidence", "date", "order", "idle", "calculation"])
def test_record_mutation(change):
    data = verify.record()
    if change == "absent":
        del data["sources"]["smirne2015"]
    elif change == "digest":
        data["sources"]["xenon2026"]["members"]["main.tex"] = "ab" * 32
    elif change == "line":
        statement(data, "carlesso2022", "C-eq2")["line"] += 1
    elif change == "fragment":
        statement(data, "xenon2026", "X-abs")["fragment"] = "the original values are excluded"
    elif change == "version":
        data["sources"]["xenon2026"]["link"] = "https://arxiv.org/abs/2506.05507v1"
    elif change == "verdict":
        claim(data, "b8")["verdict"] = "supported"
    elif change == "unqualified":
        del claim(data, "a4")["qualification"]
    elif change == "replacement":
        del claim(data, "a4")["replacement"]
    elif change == "evidence":
        claim(data, "a1")["evidence"].append("Z-9")
    elif change == "date":
        data["read_on"] = "2026-12-18"
    elif change == "order":
        data["claims"].reverse()
    elif change == "idle":
        claim(data, "b2")["evidence"].remove("D4")
        claim(data, "b4")["evidence"].remove("D4")
        claim(data, "r10")["evidence"].remove("D4")
    else:
        data["derivations"][3]["check"] = "csl_keeps_identity"
    with pytest.raises(ValueError):
        verify.validate(data)


@pytest.mark.parametrize("change", ["sentence", "added", "kind", "ledger", "chapter", "remark", "cited", "proof"])
def test_text_mutation(change):
    data = verify.record()
    printed = rewritten(data, forward=False)
    text = dict(printed)
    if change == "sentence":
        text["map"] = text["map"].replace("keeps an even spread even", "keeps every spread even")
    elif change == "added":
        text["map"] = text["map"].replace(claim(data, "b1")["text"], claim(data, "b1")["text"] + ". Every such model is excluded")
    elif change == "kind":
        text["map"] = text["map"].replace("the reading is mine | ch21_keeping.py", "cited | ch21_keeping.py")
    elif change == "ledger":
        text["book"] = text["book"].replace("108b.\\enspace Some collapse models", "108b.\\enspace Several collapse models")
    elif change == "chapter":
        text["book"] = text["book"].replace(claim(data, "b7")["text"], "The XENON collaboration excluded these versions.")
    elif change == "remark":
        text["spec"] = text["spec"].replace("passes this particular test", "passes every test")
    elif change == "cited":
        text["spec"] = text["spec"].replace("and $Y$ is finite and closed", "and $Y$ is closed")
    else:
        text["spec"] = text["spec"].replace(verify.EQUAL_ENERGIES, "thermal state is uniform")
    assert text != printed
    with pytest.raises(ValueError, match="Revisit the reading"):
        verify.status(data, text)


def anticommutator(hop, mass, corr, coefficient):
    """A trace-preserving term that is not a double commutator."""
    inner = verify.double_commutator(hop, mass, corr, coefficient)

    def generator(x):
        part, hamiltonian = inner(x)
        lower = verify.unit(len(x), 0, 1)
        gain = verify.mul(verify.mul(lower, x), verify.flip(lower))
        rate = verify.mul(verify.flip(lower), lower)
        loss = verify.times(F(1, 2), verify.add(verify.mul(rate, x), verify.mul(x, rate)))
        return verify.add(part, verify.add(gain, loss, -1)), hamiltonian
    return generator


@pytest.mark.parametrize("wrong", [
    lambda: verify.csl_keeps_identity(build=anticommutator),
    lambda: verify.ito_average(printed=F(-1, 2)),
    lambda: verify.grw_keeps_identity(bell={0: F(7, 9), 1: F(4, 9), 4: F(1, 3)}),
    lambda: verify.dissipative_moves_identity(cases=((2, 0, 3),)),
    lambda: verify.thermal_point(power=6),
    lambda: verify.thermal_point(cases=((2, 0, 3),)),
    lambda: verify.xenon_arithmetic(limit90=F(1, 50), limit95=F(1, 40)),
    lambda: verify.xenon_arithmetic(limit90=F(1, 1000), limit95=F(2, 1000)),
])
def test_calculation_mutation(wrong):
    with pytest.raises(ValueError):
        wrong()


def test_changed_source_fails_the_online_check():
    data = verify.record()

    def altered(link):
        name = next(key for key, item in data["sources"].items() if item["archive"]["link"] == link)
        buffer = io.BytesIO()
        with tarfile.open(fileobj=buffer, mode="w:gz") as archive:
            for member in data["sources"][name]["members"]:
                rows = [""] * 1200
                for entry in data["sources"][name]["statements"]:
                    if entry["member"] == member:
                        rows[entry["line"] - 1] += entry["fragment"]
                blob = "\n".join(rows).encode()
                info = tarfile.TarInfo(member)
                info.size = len(blob)
                archive.addfile(info, io.BytesIO(blob))
        return buffer.getvalue()

    with pytest.raises(ValueError, match="Full text differs for carlesso2022"):
        verify.refetch(data, get=altered)


def test_written_corrections_agree_with_the_record():
    page = (verify.HERE / "README.md").read_text(encoding="utf8")
    for entry in verify.record()["claims"]:
        if "replacement" in entry:
            assert f"```\n{entry['replacement']}\n```" in page
            assert not entry["text"] or f"```\n{entry['text']}\n```" in page
