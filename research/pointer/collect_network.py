"""Read-only collectors for the preregistered Ethereum and CT cases (Python standard library)."""

import argparse
from datetime import datetime, timezone
import base64
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile
from urllib.parse import urlencode
from urllib.request import Request, urlopen


def fetch(url, body=None):
    req = Request(
        url,
        data=None if body is None else json.dumps(body).encode(),
        headers={"User-Agent": "Thiele-Pointer-Audit/1.0", "Content-Type": "application/json"},
    )
    with urlopen(req, timeout=25) as r:
        return r.read()


def rpc(endpoint, method, args):
    reply = json.loads(fetch(endpoint, dict(jsonrpc="2.0", id=1, method=method, params=args)))
    if reply.get("id") != 1 or "result" not in reply or reply["result"] is None:
        raise ValueError(f"{method}: no result: {reply.get('error')}")
    return reply["result"]


def next_fee(parent):
    base, used, limit = [int(parent[k], 16) for k in ("baseFeePerGas", "gasUsed", "gasLimit")]
    target = limit // 2
    delta = base * abs(used - target) // target // 8
    if used > target:
        return base + max(1, delta)
    return base - delta


def ethereum(endpoint, explorer):
    chain = rpc(endpoint, "eth_chainId", [])
    if int(chain, 16) != 1:
        raise ValueError("registered chain is Ethereum mainnet")
    fields = (
        "number hash parentHash baseFeePerGas gasUsed gasLimit miner receiptsRoot stateRoot".split()
    )
    rows = []
    candidates = []
    corroboration = []
    for n in range(22000000, 22000017):
        block = rpc(endpoint, "eth_getBlockByNumber", [hex(n), True])
        if int(block["number"], 16) != n:
            raise ValueError("wrong block height")
        rows.append({k: block[k] for k in fields})
        try:
            other = json.loads(fetch(f"{explorer}/api/v2/blocks/{n}"))
            corroboration.append(
                dict(
                    height=n,
                    hash=other["hash"],
                    matches=other["hash"].lower() == block["hash"].lower(),
                )
            )
        except (OSError, KeyError, ValueError) as exc:
            corroboration.append(dict(height=n, error=str(exc)))
        if n == 22000016:
            break
        record = dict(height=n, status="no traced successful contract transaction")
        for tx in block["transactions"]:
            rec = rpc(endpoint, "eth_getTransactionReceipt", [tx["hash"]])
            if rec["blockHash"] != block["hash"]:
                raise ValueError("receipt does not match sampled block")
            if int(rec["status"], 16) == 0:
                continue
            try:
                trace = rpc(
                    endpoint,
                    "debug_traceTransaction",
                    [
                        tx["hash"],
                        {"disableMemory": True, "disableStorage": True, "disableStack": True},
                    ],
                )
            except (OSError, ValueError) as exc:
                record.update(status="coverage unavailable", reason=str(exc))
                break
            steps = trace["structLogs"]
            if not steps and tx.get("to") is not None:
                # An empty trace can also be a contract with STOP or a precompile.
                # Without a prestate trace we cannot unambiguously skip that candidate.
                record.update(
                    status="cannot identify first contract from an empty trace",
                    transaction=tx["hash"],
                )
                break
            record.update(
                status="observed instructions",
                transaction=tx["hash"],
                executed_sstore=sum(s.get("op") == "SSTORE" for s in steps),
                scope="Opcode count before any internal call rollback; receipt success alone does not prove every write persisted.",
            )
            break
        candidates.append(record)
    observations = []
    for p, c in zip(rows, rows[1:]):
        observations.append(
            dict(
                parent=p["hash"],
                child=c["hash"],
                parent_link=c["parentHash"] == p["hash"],
                predicted=next_fee(p),
                observed=int(c["baseFeePerGas"], 16),
            )
        )
    return dict(
        chain=chain,
        endpoint=endpoint,
        headers=rows,
        candidates=candidates,
        checks=observations,
        explorer=corroboration,
    )


def sha(data):
    return hashlib.sha256(data).digest()


def verify_signed(key, message, signature, der=False):
    with tempfile.TemporaryDirectory() as temp:
        folder = Path(temp)
        pub = folder / "pub"
        msg = folder / "msg"
        sig = folder / "sig"
        pub.write_bytes(key)
        msg.write_bytes(message)
        sig.write_bytes(signature)
        cmd = ["openssl", "dgst", "-sha256", "-verify", str(pub), "-signature", str(sig)]
        if der:
            cmd.extend(["-keyform", "DER"])
        subprocess.run(cmd + [str(msg)], check=True, stdout=subprocess.DEVNULL)


def certificate_transparency(list_url, list_signature_url, pubkey, *, read=fetch):
    raw = read(list_url)
    verify_signed(pubkey.read_bytes(), raw, read(list_signature_url))
    directory = json.loads(raw)
    instant = datetime(2026, 12, 9, tzinfo=timezone.utc)

    def at(text):
        return datetime.fromisoformat(text.replace("Z", "+00:00"))

    logs = []
    for operator in directory["operators"]:
        for log in operator.get("logs", []):
            interval = log.get("temporal_interval")
            if interval and "usable" in log.get("state", {}):
                if at(interval["start_inclusive"]) <= instant < at(interval["end_exclusive"]):
                    logs.append(log)
    if not logs:
        raise ValueError("no eligible v1 log")
    log = min(logs, key=lambda l: l["log_id"])
    url = log["url"].rstrip("/") + "/ct/v1/"
    head = json.loads(read(url + "get-sth"))
    size = head["tree_size"]
    if size < 1:
        raise ValueError("no leaf zero")
    root = base64.b64decode(head["sha256_root_hash"], validate=True)
    key = base64.b64decode(log["key"], validate=True)
    if sha(key) != base64.b64decode(log["log_id"], validate=True):
        raise ValueError("log ID and signing key differ")
    tls = base64.b64decode(head["tree_head_signature"], validate=True)
    if (
        len(root) != 32
        or tls[:1] != b"\x04"
        or tls[1:2] not in (b"\x01", b"\x03")
        or len(tls) - 4 != int.from_bytes(tls[2:4], "big")
    ):
        raise ValueError("unsupported tree head signature")
    verify_signed(
        key, b"\x00\x01" + struct.pack(">QQ", head["timestamp"], size) + root, tls[4:], der=True
    )
    entry = json.loads(read(url + "get-entries?start=0&end=0"))["entries"][0]["leaf_input"]
    leaf = sha(b"\x00" + base64.b64decode(entry, validate=True))
    proof = json.loads(
        read(
            url
            + "get-proof-by-hash?"
            + urlencode(dict(hash=base64.b64encode(leaf).decode(), tree_size=size))
        )
    )
    if proof["leaf_index"] != 0 or len(proof["audit_path"]) != (size - 1).bit_length():
        raise ValueError("incorrect location or path length for leaf zero")
    node = leaf
    for sibling in proof["audit_path"]:
        other = base64.b64decode(sibling, validate=True)
        if len(other) != 32:
            raise ValueError("malformed sibling hash")
        node = sha(b"\x01" + node + other)
    if node != root:
        raise ValueError("invalid inclusion proof")
    return dict(
        list_version=directory["version"],
        list_sha256=sha(raw).hex(),
        log=log,
        head=head,
        leaf_input=entry,
        proof=proof,
        inclusion_verified=True,
    )


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_subparsers(required=True, dest="case")
    eth = mode.add_parser("ethereum")
    eth.add_argument("--rpc", default="https://ethereum-rpc.publicnode.com")
    eth.add_argument("--explorer", default="https://eth.blockscout.com")
    ct = mode.add_parser("ct")
    ct.add_argument("--trusted-pem", required=True, type=Path)
    ct.add_argument("--list-url", default="https://www.gstatic.com/ct/log_list/v3/log_list.json")
    ct.add_argument(
        "--signature-url", default="https://www.gstatic.com/ct/log_list/v3/log_list.sig"
    )
    args = ap.parse_args()
    result = (
        ethereum(args.rpc, args.explorer)
        if args.case == "ethereum"
        else certificate_transparency(args.list_url, args.signature_url, args.trusted_pem)
    )
    print(json.dumps(result, indent=2))
