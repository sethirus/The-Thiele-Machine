"""Regression checks for the published circuit, edition and network evidence contracts."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sqlite3
import sys

import pytest

from tower.receipt_service import Authority, CLAIM
from research.pointer.collect_network import next_fee

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "research/uncomputation"))
from bench import fixture
from compile_qasm import Circuit, Gate, compile_oracle, metrics, parse, verify
import tree_schedule


def test_live_reset_requires_the_classical_contract():
    original = fixture("chain", 4)
    reset = compile_oracle(original, 3, marks=1, classical=True)
    assert metrics(reset)["reset"] == 1
    verify(original, reset, classical=True)
    with pytest.raises(ValueError, match="unrestricted quantum"):
        verify(original, reset, classical=False)


def test_fixed_room_compilation_preserves_output_and_cleans_work():
    original = fixture("chain", 29)
    for method, size, depth in [("mix", 179, 165), ("pennies", 183, 160)]:
        emitted = compile_oracle(original, 5, scheduler=method)
        verified = parse(emitted.qasm())
        verify(original, verified, classical=False)
        assert (metrics(verified)["gates"], metrics(verified)["depth"]) == (size, depth)
        dirty = Circuit(verified.inputs, 5, verified.gates + [Gate("x", ("work[1]",))])
        with pytest.raises(ValueError, match="nonzero output scratch"):
            verify(original, dirty, classical=False)


def test_qasm_rejects_aliased_gate_and_wrong_output():
    source = fixture("chain", 4).qasm()
    with pytest.raises(ValueError, match="aliased"):
        parse(source.replace("data[0],data[1]", "data[0],data[0]"))
    with pytest.raises(ValueError, match="copy"):
        compile_oracle(parse(source.replace("cx work[3],answer[0]", "cx work[2],answer[0]")), 3)


def test_tree_plays_are_legal_at_the_least_stock_and_above():
    for h in range(1, 9):
        least = tree_schedule.stock(h)
        play = tree_schedule.clnv(h)
        assert len(play) == tree_schedule.t(h)
        assert tree_schedule.replay(h, play)[1:] == (least, {1})
        for slots in (least, least + 1, least + 3):
            n, peak, board = tree_schedule.replay(h, tree_schedule.plan(h, slots))
            assert n == tree_schedule.moves(h, slots) <= tree_schedule.t(h)
            assert peak <= slots and board == {1}
    with pytest.raises(ValueError):
        tree_schedule.moves(4, tree_schedule.stock(4) - 1)
    assert [tree_schedule.t(h) for h in range(7)] == [1, 5, 21, 65, 199, 599, 2397]


def test_tree_plans_against_exact_search():
    for h in (2, 3):
        for slots in range(tree_schedule.stock(h), tree_schedule.size(h)):
            best = tree_schedule.exact_moves(h, slots)
            improved = tree_schedule.improve(h, slots, tree_schedule.plan(h, slots))
            assert len(improved) == best <= tree_schedule.moves(h, slots)
    assert tree_schedule.exact_moves(3, 5) is None
    play = tree_schedule.improve(4, 7, tree_schedule.plan(4, 7))
    assert len(play) == tree_schedule.HEIGHT4_OPTIMA[7] == 155


def test_tree_oracle_reaches_at_the_least_stock():
    for h in range(1, 10):
        least = tree_schedule.reach_stock(h)
        assert tree_schedule.least_reach_slots(h) == least
        n, peak, board = tree_schedule.replay(h, tree_schedule.oracle_play(h, least))
        assert peak <= least and 1 in board
    assert len(tree_schedule.oracle_play(4, 6, polish=True)) == 84  # exact least reach
    # the chain recursion matches published Reqomp on the 31-node chain (reqomp.csv)
    assert [2 * tree_schedule.chain_reach(31, p)[0] for p in (6, 7, 8, 9)] == [152, 122, 108, 106]


def test_tree_oracle_compiles_clean_at_least_stock():
    original = fixture("tree", 31)
    emitted = compile_oracle(original, 6)
    checked = parse(emitted.qasm())
    verify(original, checked, classical=False)
    assert (metrics(checked)["ccx"], metrics(checked)["scratch"]) == (168, 6)
    with pytest.raises(ValueError, match="no schedule"):
        compile_oracle(original, 5)


def test_edit_and_publication_share_a_serial_order(tmp_path):
    db = tmp_path / "auth.sqlite"
    authority = Authority(db)

    def request(op, **kwargs):
        return authority.request(dict(name="my list", op=op, **kwargs))

    request("create", policy="value", value=[1, 2])
    token = request("check", edition=1, claim=CLAIM)["token"]
    with pytest.raises(ValueError):
        request("publish", edition=True, claim=CLAIM, token=token)

    def publish():
        try:
            return request("publish", edition=1, claim=CLAIM, token=token)["value"]
        except ValueError as error:
            assert str(error) == "historical receipt"
            return None

    with ThreadPoolExecutor(2) as pool:
        published = pool.submit(publish)
        edited = pool.submit(request, "write", edition=1, value=[2, 1])
        assert edited.result()["edition"] == 2
        value = published.result()
    with sqlite3.connect(db) as conn:
        records = conn.execute("SELECT payload FROM publication").fetchall()
    assert (value, records) in [(None, []), ([1, 2], [("[1,2]",)])]
    assert publish() is None
    assert request("check", edition=2, claim=CLAIM) == {"passed": False}
    request("write", edition=2, value=[1, 2])
    assert request("cached", edition=3, claim=CLAIM)["checked_edition"] == 1
    assert publish() is None


def test_registered_fee_rounding():
    def fee(base, used):
        return next_fee(dict(baseFeePerGas=hex(base), gasUsed=hex(used), gasLimit=hex(200)))

    assert [fee(80, amount) for amount in (0, 99, 100, 101, 200)] == [70, 80, 80, 81, 90]


def test_ethereum_tracers_are_complete_programs():
    from research.pointer import collect_ethereum_reliance as eth

    # Every placeholder but the per-call watch list is filled before a tracer is sent.
    assert "TABLE" not in eth.TAINT_TRACER and "ARITH" not in eth.TAINT_TRACER
    assert eth.TAINT_TRACER.count("WATCH") == 1 and "WATCH" not in eth.SAMPLE_TRACER


def test_ethereum_scoring_follows_amendment_one():
    from research.pointer.collect_ethereum_reliance import score

    def run(*verdicts):
        s = score([dict(verdict=v) for v in verdicts])
        return s["a"], s["b"], s["c"]

    assert run("pass", "pass") == ("pass", "pass", "pass")
    assert run("pass", "fail") == ("fail", "fail", "pass")
    assert run("pass", "pass", "fail") == ("fail", "pass", "pass")
    assert run("pass", "inconclusive", "inconclusive") == ("inconclusive", "inconclusive", "pass")
    assert run("fail", "fail") == ("fail", "fail", "fail")
    assert score([dict(verdict="pass")] * 99 + [dict(verdict="fail")] * 112)["b"] == "fail"


def test_recorded_ethereum_score_matches_its_records():
    import gzip
    import json
    from research.pointer.collect_ethereum_reliance import score

    obs = ROOT / "research/pointer/observations"
    full = json.loads(gzip.decompress((obs / "ethereum_reliance.json.gz").read_bytes()))
    summary = json.loads((obs / "ethereum_reliance_summary.json").read_text())
    assert score(full["records"]) == full["score"] == summary["score"]
    assert summary["score"]["N"] == sum(row["records"] for row in summary["per_transaction"])
