"""Run the registered writer and two readers against a named SQLite CLI."""

import argparse
from contextlib import contextmanager
import json
from pathlib import Path
import subprocess
import tempfile


@contextmanager
def client(cli, db):
    proc = subprocess.Popen(
        ["stdbuf", "-oL", cli, "-batch", "-bail", str(db)],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        text=True,
    )

    def query(sql):
        proc.stdin.write(sql + "\n.print END-POINTER-RESPONSE\n")
        proc.stdin.flush()
        result = []
        for line in proc.stdout:
            if line.rstrip("\n") == "END-POINTER-RESPONSE":
                return result
            result.append(line.rstrip("\n"))
        raise RuntimeError(f"client stopped at {sql!r}")

    try:
        yield query
    finally:
        proc.stdin.close()
        proc.stdout.close()
        if proc.wait() != 0:
            raise RuntimeError("SQLite CLI terminated unsuccessfully")


def audit(cli):
    act = "SELECT edition, value, value*value FROM record;"
    with tempfile.TemporaryDirectory() as tmp:
        db = Path(tmp) / "store.sqlite"
        with client(cli, db) as write, client(cli, db) as old:
            (version,) = write("SELECT sqlite_version() || char(32) || sqlite_source_id();")
            (journal,) = write("PRAGMA journal_mode=WAL;")
            write(
                "CREATE TABLE record(edition INTEGER,value INTEGER); INSERT INTO record VALUES(0,0);"
            )
            start = old("BEGIN; " + act)
            write("BEGIN IMMEDIATE; UPDATE record SET edition=1,value=1; COMMIT;")
            old_after = old(act)
            with client(cli, db) as new:
                new_after = new(act)
                write("BEGIN IMMEDIATE; UPDATE record SET edition=2,value=2;")
                before_rollback = new(act)
                write("ROLLBACK;")
                after_rollback = new(act)
            old("COMMIT;")
        with client(cli, db) as reader:
            reopened = reader(act)
    return dict(
        implementation=version,
        journal=journal,
        before=start,
        old_after_commit=old_after,
        new_after_commit=new_after,
        while_uncommitted=before_rollback,
        after_rollback=after_rollback,
        reopened=reopened,
    )


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("sqlite3")
    print(json.dumps(audit(ap.parse_args().sqlite3), indent=2))
