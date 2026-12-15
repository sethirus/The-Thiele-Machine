"""Replay the three desks and test precisely which copy has to survive."""
from contextlib import closing, contextmanager
import json
from pathlib import Path
import sqlite3
import subprocess
import sys
import tempfile
import time

import pytest

from tower.receipt_service import CLAIM, call

ROOT = Path(__file__).resolve().parents[1]
TRIAL = ROOT / "tower/examples/receipt_trials.py"


def test_three_desks_reproduce_the_printed_counts():
    # Check both the archived observation and a fresh client/server run.
    # Machine-dependent timings are not a prediction about another host.
    replay = subprocess.check_output([sys.executable, str(TRIAL)], cwd=ROOT,
                                     text=True, timeout=120)
    for report in (json.loads(TRIAL.with_suffix(".json").read_text()), json.loads(replay)):
        assert report["runs"] == 25
        assert report["columns"] == ["reported status", "digest-checked submitted log", "receipt service"]
        assert report["accepted"] == {
            "self_report_without_success": [25, 25, 0],
            "genuine_check": [25, 25, 25],
            "changed_before_release": [25, 25, 0],
            "restore_client_snapshot": [25, 25, 0],
            "same_value_different_edition": [25, 25, 0],
            "reuse_for_equal_value": [25, 25, 25],
        }


@contextmanager
def running(db):
    # Fresh short socket path even when pytest's temp directory is long.
    with tempfile.TemporaryDirectory() as folder:
        endpoint = Path(folder) / "desk.sock"
        proc = subprocess.Popen([sys.executable, str(ROOT / "tower/receipt_service.py"),
                                 "--db", str(db), "--socket", str(endpoint)])
        try:
            for _ in range(200):
                assert proc.poll() is None
                try:
                    call(endpoint, op="inspect", token="startup")
                except (FileNotFoundError, ConnectionRefusedError):
                    time.sleep(0.025)
                    continue
                except ValueError as exc:
                    assert str(exc) == "unknown receipt"
                    break
                pytest.fail("unexpected receipt in fresh fixture")
            else:
                pytest.fail("service did not become ready")
            yield endpoint
        finally:
            proc.terminate()
            proc.wait(timeout=10)


def test_surviving_authority_and_whole_snapshot_have_different_answers(tmp_path):
    db = tmp_path / "live.sqlite"
    old = tmp_path / "earlier.sqlite"
    with running(db) as desk:
        call(desk, op="create", name="cards", value=[1, 2], policy="value")
        checked = call(desk, op="check", name="cards", claim=CLAIM, edition=1)
        ticket = dict(name="cards", claim=CLAIM, edition=1, token=checked["token"])
        with closing(sqlite3.connect(db)) as source, closing(sqlite3.connect(old)) as copy:
            source.backup(copy)
        call(desk, op="write", name="cards", edition=1, value=[3, 1])

    with running(db) as desk:
        with pytest.raises(ValueError, match="historical receipt"):
            call(desk, op="publish", **ticket)
        assert call(desk, op="check", name="cards", claim=CLAIM, edition=2) == {"passed": False}
        call(desk, op="write", name="cards", edition=2, value=[1, 2])
        cached = call(desk, op="cached", name="cards", claim=CLAIM, edition=3)
        assert cached == dict(reusable=True, historical_token=ticket["token"],
                              checked_edition=1, current_edition=3)
        for field, changed in (("edition", 3), ("claim", "different"), ("name", "other")):
            with pytest.raises(ValueError, match="does not cover"):
                call(desk, op="publish", **{**ticket, field: changed})
        new = call(desk, op="check", name="cards", claim=CLAIM, edition=3)
        latest = dict(ticket, edition=3, token=new["token"])
        assert new["token"] != ticket["token"]
        assert call(desk, op="publish", **latest)["value"] == [1, 2]

    # A lost reply may lead the client to retry. Only one publication survives.
    with running(db) as desk:
        assert call(desk, op="publish", **latest)["edition"] == 3
    with closing(sqlite3.connect(db)) as check:
        assert check.execute("SELECT token FROM publication").fetchall() == [(new["token"],)]

    # Negative control. No external clock or witness survives in this copy.
    with running(old) as desk:
        assert call(desk, op="publish", **ticket)["edition"] == 1
        with pytest.raises(ValueError, match="unknown receipt"):
            call(desk, op="inspect", token=new["token"])


def test_policy_and_failed_transaction_survive_restart(tmp_path):
    db = tmp_path / "cache.sqlite"
    with running(db) as desk:
        for policy, options in (("finite", {"editions": 2}), ("invalidate", {})):
            call(desk, op="create", name=policy, value=[0], policy=policy, **options)
            call(desk, op="check", name=policy, claim=CLAIM, edition=1)
            call(desk, op="write", name=policy, value=[0], edition=1)
        call(desk, op="check", name="invalidate", claim=CLAIM, edition=2)
        # Invalidation starts before serialization. Bad input must roll back both.
        with pytest.raises(ValueError):
            call(desk, op="write", name="invalidate", value=[False], edition=2)
    with running(db) as desk:
        assert call(desk, op="state", name="invalidate")["merge_charges"] == 1
        assert call(desk, op="cached", name="invalidate", claim=CLAIM, edition=2)["reusable"]
        with pytest.raises(ValueError, match="exhausted"):
            call(desk, op="write", name="finite", edition=2, value=[1])
