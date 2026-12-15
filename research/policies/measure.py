"""Collect the local comparison specified in protocol.md. Refuse to overwrite a run."""
import hashlib
import itertools
import json
from pathlib import Path
import platform
import random
import sqlite3
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
POLICIES = ("fee", "bond", "barrier")
ORDERS = tuple(itertools.permutations(POLICIES))
PLAN = "c4c1021"


def workloads():
    for seed in range(12):
        for conflicts, budget in itertools.product((0, 4, 32), (96, 128)):
            stream = [(page, reader, -page if reader == "B" and page <= conflicts else page)
                      for page in range(1, 65) for reader in "AB"]
            random.Random(seed).shuffle(stream)
            for policy in ORDERS[seed % 6]:
                yield seed, conflicts, budget, policy, stream


def prepare(db, budget):
    mode, = db.execute("PRAGMA journal_mode=WAL").fetchone()
    db.execute("PRAGMA synchronous=FULL")
    if mode != "wal" or db.execute("PRAGMA synchronous").fetchone() != (2,):
        raise RuntimeError("storage settings unavailable")
    db.executescript("""
        CREATE TABLE receipt(page INTEGER, reader TEXT, value INTEGER,
                            PRIMARY KEY(page,reader)) WITHOUT ROWID;
        CREATE TABLE purse(available INTEGER CHECK(available >= 0),
                           reserved INTEGER CHECK(reserved >= 0), spent INTEGER);
    """)
    db.execute("INSERT INTO purse VALUES (?,0,0)", (budget,))


def submit(db, policy, request):
    page, _, value = request
    db.execute("BEGIN IMMEDIATE")
    if policy == "barrier":
        conflict = db.execute("SELECT 1 FROM receipt WHERE page=? AND value<>?",
                              (page, value)).fetchone()
        ok = conflict is None
    else:
        column = {"fee": "spent", "bond": "reserved"}[policy]
        ok = db.execute(f"UPDATE purse SET available=available-1, {column}={column}+1 "
                        "WHERE available>0").rowcount == 1
    if ok:
        db.execute("INSERT INTO receipt VALUES (?,?,?)", request)
    db.commit()
    return ok


def settle(db, policy):
    db.execute("BEGIN IMMEDIATE")
    pages = [p for p, in db.execute(
        "SELECT page FROM receipt GROUP BY page HAVING MIN(value)<>MAX(value) ORDER BY page")]
    reserved, = db.execute("SELECT reserved FROM purse").fetchone()
    if policy == "bond":
        count = 2*len(pages)
        db.execute("UPDATE purse SET available=available+reserved-?, spent=?, reserved=0",
                   (count, count))
    db.commit()
    return pages, reserved


def trial(path, seed, conflicts, budget, policy, stream):
    db = sqlite3.connect(path, isolation_level=None)
    actions = []
    try:
        prepare(db, budget)
        start = time.process_time_ns()
        for request in stream:
            mark = time.perf_counter_ns()
            accepted = submit(db, policy, request)
            delay = time.perf_counter_ns() - mark
            actions.append([*request, accepted, delay])
        mark = time.perf_counter_ns()
        contradictions, peak = settle(db, policy)
        settlement = time.perf_counter_ns() - mark
        cpu = time.process_time_ns() - start
    finally:
        db.close()

    db = sqlite3.connect(path)
    try:
        receipts = list(db.execute("SELECT * FROM receipt ORDER BY page,reader"))
        balance = db.execute("SELECT * FROM purse").fetchone()
    finally:
        db.close()
    if receipts != sorted(tuple(r[:3]) for r in actions if r[3]):
        raise ValueError("receipt changed after reopen")
    return dict(seed=seed, conflicts=conflicts, budget=budget, policy=policy,
                actions=actions, reopened=receipts, contradictions=contradictions,
                peak=peak, balance=balance, cpu_ns=cpu, settle_ns=settlement)


def collect(output):
    metadata = dict(protocol=PLAN, python=platform.python_version(), sqlite=sqlite3.sqlite_version,
                    os=platform.system(), arch=platform.machine(), release=platform.release(),
                    collector=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                    plan=hashlib.sha256((HERE / "protocol.md").read_bytes()).hexdigest())
    with Path(output).open("x", encoding="utf-8") as dest, tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(metadata), file=dest)
        for i, args in enumerate(workloads()):
            print(json.dumps(trial(Path(tmp)/str(i), *args), separators=(",", ":")), file=dest)


if __name__ == "__main__":
    collect(sys.argv[1])
