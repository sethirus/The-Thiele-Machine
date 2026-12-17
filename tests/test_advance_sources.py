import json

import pytest

from research.frame.advance import stress, verify


def record():
    return json.loads((verify.HERE / "sources.json").read_text())


def test_record():
    verify.validate(record())
    verify.scope()
    verify.cases()


def test_write_up_names_every_source():
    text = (verify.HERE / "README.md").read_text()
    for part in verify.README:
        assert part in text
    for version, _ in verify.PAPERS.values():
        assert version in text
    for host in verify.REFUSED:
        assert host in text


@pytest.mark.parametrize("change", ["absent", "line", "version", "link", "date", "index", "refusal", "screen", "found"])
def test_source_mutation(change):
    data = record()
    if change == "absent":
        del data["papers"]["pastawski"]
    elif change == "line":
        data["papers"]["bgh"]["statements"]["13:644"] = "the storage time is O(n3 )."
    elif change == "version":
        data["papers"]["overhead"]["version"] = "2202.00119v1"
    elif change == "link":
        data["papers"]["bgh"]["link"] += "x"
    elif change == "date":
        data["read"] = "2026-12-14"
    elif change == "index":
        data["indices"]["arxiv_abstract_page"]["versions"] = 2
    elif change == "refusal":
        del data["refused"]["scholar.google.com"]
    elif change == "screen":
        del data["screened"]["2007.13506v2"]["words"]["fresh"]
    else:
        data["indices"]["arxiv_ids_listed"].append("0904.4861")
    with pytest.raises(ValueError):
        verify.validate(data)


def test_unquoted_change_fails_full_check(monkeypatch):
    data = record()
    rows = [""] * 645
    pages = {}
    for key, row in data["papers"]["bgh"]["statements"].items():
        page, n = map(int, key.split(":"))
        rows[n-1] = row
        pages[n] = page
    breaks = {min(n for n, q in pages.items() if q == page) for page in set(pages.values())}
    text = ""
    page = 1
    for n, row in enumerate(rows, 1):
        # put each form feed just before the first recorded line of its page
        while n in breaks and page < pages[n]:
            text += "\f"
            page += 1
        text += row + ("\n" if n < len(rows) else "")
    assert {k: verify.lines(text)[k] for k in data["papers"]["bgh"]["statements"]} == data["papers"]["bgh"]["statements"]

    def fake(args, input=None):
        return b"another file" if args[0] == "curl" else text.encode()
    monkeypatch.setattr(verify, "check_output", fake)
    with pytest.raises(ValueError, match="Full text differs for bgh"):
        verify.validate(data, online=True)


def test_local_statement_change_is_seen(tmp_path):
    for path in verify.LOCAL:
        target = tmp_path / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text((verify.ROOT / path).read_text())
    verify.scope(tmp_path)
    lean = tmp_path / "research/frame/Lifetime.lean"
    lean.write_text(lean.read_text().replace("(∀ j, (Φ j).map 1 = 1) →", "(∀ j, (Φ j).IsUnitary) →"))
    with pytest.raises(ValueError, match="Lifetime.lean lacks"):
        verify.scope(tmp_path)


def test_formulas_agree():
    for p, delta in ((0.1, 0.4), (0.25, 0.25), (0.01, 0.4)):
        k, ceiling, floor, start = verify.constants(p, delta)
        mine = stress.lean_constants(p, delta)
        assert abs(k - mine["K"]) < 1e-9*k
        assert abs(ceiling - mine["C"]) < 1e-9*ceiling
        assert abs(floor - mine["c"]) < 1e-12
        assert abs(start - mine["log2_n_ceiling_starts"]) < 1e-6*start


def test_block_majority_score():
    for p, l, t in ((0.1, 3, 1), (0.1, 3, 2), (0.2, 3, 3), (0.05, 5, 1)):
        n, f = stress.majority_run(p, l, t)
        q = stress.majority_failure(p, l)
        assert n == 1 + t*(l-1)
        assert abs(f - (1 + (1-2*q)**t)/2) < 1e-9
        assert f >= 1 - t*q - 1e-12
        assert t <= stress.linear_ceiling(n, p, f)


def test_no_found_protocol_beats_the_linear_ceiling():
    for n, p in ((1, 0.1), (2, 0.25), (3, 0.1)):
        found = stress.best_scores(n, p, range(1, 5), restarts=2, seed=n)
        bare = [(1 + (1-2*p)**T)/2 for T in range(1, 5)]
        for T, f in found.items():
            assert f >= bare[T-1] - 1e-9
            assert f <= 0.5 + 1e-9 or T <= stress.linear_ceiling(n, p, f) + 1e-9
        if n < 3:
            assert max(abs(found[T] - bare[T-1]) for T in found) < 1e-6
    # three wires already beat the bare qubit: one round of the sign code
    assert abs(stress.best_scores(3, 0.1, [1], restarts=2, seed=3)[1] - 0.972) < 1e-6


def test_one_layer_always_costs():
    assert 0 < stress.layer_drop(2, 0.1, 60) < 1
    for l in (1, 3, 5):
        coherence, drop = stress.code_drop(0.1, l)
        assert abs(drop - stress.majority_failure(0.1, l)) < 1e-9
        assert abs(coherence - l*0.6931471805599453) < 1e-6


def test_criteria_examples():
    facts = stress.criteria()
    assert abs(facts["damped_negativity"] - 0.075) < 1e-9
    assert facts["damped_score"] < 0.5 and facts["damped_certificate_slack"] > 0
    assert facts["hs_gap_n9"] < 0.06
    assert facts["two_qubit_trace_distance_over_negativity"] <= 8


def test_kept_imports_come_first():
    frame = verify.ROOT / "research/frame"
    modules = verify.order("advance/Kept", frame, [])
    assert modules[-1] == "advance/Kept" and {"Charge", "Uniform", "PairTest", "Joined"} <= set(modules)
    for place, name in enumerate(modules):
        for row in (frame / f"{name}.lean").read_text().splitlines():
            if row.startswith("import ") and row.split()[1] in modules:
                assert modules.index(row.split()[1]) < place


def test_kept_report_must_be_silent(monkeypatch):
    class Result:
        returncode = 0
        stdout = "'Kept.sealed' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]"
    monkeypatch.setattr(verify, "run", lambda *args, **kwargs: Result)
    with pytest.raises(RuntimeError, match="advance/Kept"):
        verify.lean()
