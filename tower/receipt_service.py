"""A Unix-socket authority for one checked claim, with storage outside the agent sandbox."""

import argparse
from contextlib import contextmanager
import json
import os
from pathlib import Path
import secrets
import socket
import socketserver
import sqlite3

try:
    from .engine import digest_of
except ImportError:  # Direct CLI invocation.
    from engine import digest_of


CLAIM = "integers-in-nondecreasing-order/v1"
LIMIT = 1024 * 1024
POLICIES = ("finite", "invalidate", "value")
SCHEMA = """
CREATE TABLE IF NOT EXISTS object (
    name TEXT PRIMARY KEY, edition INTEGER NOT NULL, policy TEXT NOT NULL,
    maximum INTEGER, payload TEXT NOT NULL, charges INTEGER NOT NULL DEFAULT 0
);
CREATE TABLE IF NOT EXISTS receipt (
    token TEXT PRIMARY KEY, name TEXT NOT NULL REFERENCES object(name),
    edition INTEGER NOT NULL, checker TEXT NOT NULL, payload TEXT NOT NULL,
    digest TEXT NOT NULL, UNIQUE(name, edition, checker)
);
CREATE TABLE IF NOT EXISTS publication (
    token TEXT PRIMARY KEY REFERENCES receipt(token), payload TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS cache (
    name TEXT NOT NULL, key TEXT NOT NULL, token TEXT NOT NULL REFERENCES receipt(token),
    PRIMARY KEY(name,key)
);
"""


def payload(value):
    if not isinstance(value, list) or any(type(v) is not int for v in value):
        raise ValueError("expected an array of integers")
    return json.dumps(value, separators=(",", ":"))


class Authority:
    def __init__(self, db):
        self.db = Path(db)
        with self.connection() as conn:
            conn.executescript(SCHEMA)

    @contextmanager
    def connection(self):
        conn = sqlite3.connect(self.db, isolation_level=None, timeout=15)
        conn.row_factory = sqlite3.Row
        try:
            conn.execute("PRAGMA foreign_keys=ON")
            conn.execute("BEGIN IMMEDIATE")
            yield conn
            conn.commit()
        except BaseException:
            conn.rollback()
            raise
        finally:
            conn.close()

    def request(self, req):
        if not isinstance(req, dict):
            raise ValueError("expected one request object")
        op = req["op"]
        if op not in (
            "create",
            "write",
            "check",
            "cached",
            "inspect",
            "current",
            "publish",
            "state",
        ):
            raise ValueError("unknown operation")
        with self.connection() as conn:
            if op == "create":
                policy = req["policy"]
                maximum = req.get("editions")
                name = req["name"]
                if not isinstance(name, str) or not name or len(name) > 256:
                    raise ValueError("invalid object name")
                if policy not in POLICIES:
                    raise ValueError("unknown cache policy")
                if policy == "finite":
                    if type(maximum) is not int or not 1 <= maximum <= 2**63 - 1:
                        raise ValueError("finite policy needs a positive edition count")
                elif maximum is not None:
                    raise ValueError("edition budget belongs to the finite policy")
                conn.execute(
                    "INSERT INTO object(name,edition,policy,maximum,payload) VALUES(?,1,?,?,?)",
                    (name, policy, maximum, payload(req["value"])),
                )
                return {"edition": 1}
            if op in ("inspect", "current", "publish"):
                record = conn.execute(
                    "SELECT * FROM receipt WHERE token=?", (req["token"],)
                ).fetchone()
                if record is None:
                    raise ValueError("unknown receipt")
                head = self.head(conn, record["name"])
                if op == "publish":
                    if type(req["edition"]) is not int or (
                        req["name"],
                        req["claim"],
                        req["edition"],
                    ) != (record["name"], record["checker"], record["edition"]):
                        raise ValueError("receipt does not cover this request")
                    if head["edition"] != record["edition"]:
                        raise ValueError("historical receipt")
                    conn.execute(
                        "INSERT OR IGNORE INTO publication VALUES(?,?)",
                        (record["token"], record["payload"]),
                    )
                    return dict(
                        published=True,
                        name=record["name"],
                        edition=record["edition"],
                        value=json.loads(record["payload"]),
                    )
                return dict(
                    claim=record["checker"],
                    name=record["name"],
                    edition=record["edition"],
                    digest=record["digest"],
                    current=(record["edition"] == head["edition"]),
                )
            obj = self.head(conn, req["name"])
            name, edition, policy = obj["name"], obj["edition"], obj["policy"]
            if op == "state":
                return dict(
                    name=name,
                    edition=edition,
                    policy=policy,
                    merge_charges=obj["charges"],
                    value=json.loads(obj["payload"]),
                )
            if type(req.get("edition")) is not int or req["edition"] != edition:
                raise ValueError("edition changed")
            if op == "write":
                if edition == 2**63 - 1 or (policy == "finite" and edition == obj["maximum"]):
                    raise ValueError("edition budget exhausted")
                if policy == "invalidate":
                    conn.execute("DELETE FROM cache WHERE name=?", (name,))
                conn.execute(
                    "UPDATE object SET edition=?,payload=?,charges=charges+? WHERE name=?",
                    (edition + 1, payload(req["value"]), int(policy == "invalidate"), name),
                )
                return {"edition": edition + 1}
            if req["claim"] != CLAIM:
                raise ValueError("unknown checker")
            # A value key uses the complete canonical value. Hash collisions cannot create hits.
            key = obj["payload"] if policy == "value" else str(edition)
            if op == "cached":
                found = conn.execute(
                    "SELECT r.token,r.edition FROM cache c JOIN receipt r USING(token) "
                    "WHERE c.name=? AND c.key=? AND r.checker=?",
                    (name, key, CLAIM),
                ).fetchone()
                return dict(
                    reusable=found is not None,
                    checked_edition=found["edition"] if found else None,
                    historical_token=found["token"] if found else None,
                    current_edition=edition,
                )
            values = json.loads(obj["payload"])
            if any(a > b for a, b in zip(values, values[1:])):
                return {"passed": False}
            found = conn.execute(
                "SELECT token FROM receipt WHERE name=? AND edition=? AND checker=?",
                (name, edition, CLAIM),
            ).fetchone()
            token = found["token"] if found else secrets.token_urlsafe(32)
            if not found:
                conn.execute(
                    "INSERT INTO receipt VALUES(?,?,?,?,?,?)",
                    (token, name, edition, CLAIM, obj["payload"], digest_of((CLAIM, values))),
                )
            conn.execute("INSERT OR REPLACE INTO cache VALUES(?,?,?)", (name, key, token))
            return dict(passed=True, token=token, claim=CLAIM, name=name, edition=edition)

    @staticmethod
    def head(conn, name):
        row = conn.execute("SELECT * FROM object WHERE name=?", (name,)).fetchone()
        if row is None:
            raise ValueError("unknown object")
        return row


def call(endpoint, **req):
    """Agent binding; only the service can run the minting operation."""
    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as peer:
        peer.settimeout(20)
        peer.connect(str(endpoint))
        data = json.dumps(req).encode() + b"\n"
        if len(data) > LIMIT:
            raise ValueError("request too large")
        peer.sendall(data)
        with peer.makefile("rb") as stream:
            response = json.loads(stream.readline(2 * LIMIT))
        if "error" in response:
            raise ValueError(response["error"])
        return response["result"]


class Handler(socketserver.StreamRequestHandler):
    def handle(self):
        self.connection.settimeout(15)
        try:
            message = self.rfile.readline(LIMIT + 1)
            if len(message) > LIMIT or not message.endswith(b"\n"):
                raise ValueError("incomplete or oversized request")
            response = {"result": self.server.authority.request(json.loads(message))}
        except (
            ValueError,
            KeyError,
            TypeError,
            OverflowError,
            sqlite3.IntegrityError,
            RecursionError,
        ) as error:
            response = {"error": str(error)}
        self.wfile.write(json.dumps(response).encode() + b"\n")


def serve(db, endpoint):
    # The operator owns this directory and database. The agent gets socket access only.
    authority = Authority(db)
    with socketserver.ThreadingUnixStreamServer(str(endpoint), Handler) as server:
        server.authority = authority
        os.chmod(endpoint, 0o660)
        try:
            server.serve_forever()
        finally:
            Path(endpoint).unlink(missing_ok=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--db", required=True)
    parser.add_argument("--socket", required=True)
    args = parser.parse_args()
    os.umask(0o077)
    serve(args.db, args.socket)
