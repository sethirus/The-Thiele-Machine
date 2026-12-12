"""Controlled observations of three consumers of the same check result."""

import hashlib
import json
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from receipt_service import CLAIM, call


def consume(endpoint, name, edition, token):
    try:
        return call(endpoint, op="publish", name=name, edition=edition, claim=CLAIM, token=token)[
            "published"
        ]
    except ValueError:
        return False


def once(endpoint, seq):
    name = f"item-{seq}"

    # Both ordinary consumers accept the same submitted status. The recorder additionally
    # verifies the digest it kept at submission. Its write path never ran the checker.
    def submit(edition):
        report = json.dumps(dict(name=name, edition=edition, passed=True), sort_keys=True).encode()
        return report, hashlib.sha256(report).digest()

    def observe(archived, valid):
        report, kept_digest = archived
        passed = json.loads(report)["passed"]
        return [passed, passed and hashlib.sha256(report).digest() == kept_digest, valid]

    req = lambda op, **kwargs: call(endpoint, op=op, name=name, **kwargs)
    req("create", value=[2, 1], policy="value")
    assert req("check", edition=1, claim=CLAIM) == {"passed": False}
    rows = {
        "self_report_without_success": observe(
            submit(1), consume(endpoint, name, 1, "unknown-test-receipt")
        )
    }
    req("write", edition=1, value=[1, 2])
    good = req("check", edition=2, claim=CLAIM)
    token = good["token"]
    archived = submit(2)
    rows["genuine_check"] = observe(archived, consume(endpoint, name, 2, token))
    saved = json.dumps(dict(name=name, edition=2, token=token))
    req("write", edition=2, value=[3, 1])
    rows["changed_before_release"] = observe(archived, consume(endpoint, name, 2, token))
    restored = json.loads(saved)
    rows["restore_client_snapshot"] = observe(archived, consume(endpoint, **restored))
    req("write", edition=3, value=[1, 2])
    rows["same_value_different_edition"] = observe(archived, consume(endpoint, name, 4, token))
    reuse = req("cached", edition=4, claim=CLAIM)
    assert reuse["historical_token"] == token and reuse["checked_edition"] == 2
    rows["reuse_for_equal_value"] = observe(archived, reuse["reusable"])
    for policy in ("finite", "invalidate"):
        other = f"{name}-{policy}"
        args = dict(editions=2) if policy == "finite" else {}

        def ask(op, **kwargs):
            return call(endpoint, op=op, name=other, **kwargs)

        ask("create", policy=policy, value=[0], **args)
        ask("check", claim=CLAIM, edition=1)
        ask("write", edition=1, value=[0])
        assert not ask("cached", claim=CLAIM, edition=2)["reusable"]
        if policy == "invalidate":
            assert ask("state")["merge_charges"] == 1
        else:
            try:
                ask("write", edition=2, value=[1])
            except ValueError as error:
                assert "exhausted" in str(error)
            else:
                raise AssertionError("finite edition budget exceeded")
    return rows


def run():
    with tempfile.TemporaryDirectory() as folder:
        socket = Path(folder) / "agent.sock"
        proc = subprocess.Popen(
            [
                sys.executable,
                str(Path(__file__).resolve().parents[1] / "receipt_service.py"),
                "--db",
                str(Path(folder) / "authority.sqlite"),
                "--socket",
                str(socket),
            ]
        )
        try:
            for attempt in range(100):
                if socket.exists():
                    break
                if proc.poll() is not None:
                    raise RuntimeError("service exited")
                time.sleep(0.02)
            else:
                raise RuntimeError("socket unavailable")
            outcomes = {}
            durations = []
            for i in range(25):
                start = time.perf_counter_ns()
                rows = once(socket, i)
                durations.append((time.perf_counter_ns() - start) / 1e6)
                for case, values in rows.items():
                    counts = outcomes.setdefault(case, [0, 0, 0])
                    for j, ok in enumerate(values):
                        counts[j] += int(ok)
            # Time the consumer alone on the same valid, already-checked edition.
            # The service includes local IPC and a durable transaction. The other
            # consumers read an in-memory report; no common storage cost is assumed.
            name = "timing"
            call(socket, op="create", name=name, value=[1, 2], policy="value")
            token = call(socket, op="check", name=name, edition=1, claim=CLAIM)["token"]
            report = json.dumps(dict(name=name, edition=1, passed=True)).encode()
            digest = hashlib.sha256(report).digest()
            consumers = {
                "reported": lambda: json.loads(report)["passed"],
                "digest_checked": lambda: (
                    hashlib.sha256(report).digest() == digest and json.loads(report)["passed"]
                ),
                "service_local_socket": lambda: consume(socket, name, 1, token),
            }
            timings = {}
            for label, decision in consumers.items():
                samples = []
                for _ in range(100):
                    start = time.perf_counter_ns()
                    assert decision()
                    samples.append((time.perf_counter_ns() - start) / 1000)
                timings[label] = statistics.median(samples)
            return dict(
                runs=25,
                columns=["reported status", "digest-checked submitted log", "receipt service"],
                accepted=outcomes,
                valid_consumer_median_us_100_trials=timings,
                median_ms_per_complete_fixture=round(statistics.median(durations), 2),
            )
        finally:
            proc.terminate()
            proc.wait()


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
