"""Collect the registered Ethereum headers, base-fee checks and finality evidence (Python standard library).

Headers come from the registered endpoint and are cross-checked against a second execution
endpoint and a consensus-layer (beacon) node. For each of the sixteen registered parents the
script recomputes the child's base fee from the parent's gas figures (the registered rival)
and records whether the beacon node reports the block's slot canonical and finalized.

Amendment 3's fresh sample uses the same script with the heights changed:
    python research/pointer/collect_ethereum_blocks.py --first 23000000 --suffix _amendment3 --out DIR
"""

import argparse
import hashlib
import json
from pathlib import Path
import sys
from urllib.request import Request, urlopen

sys.path.insert(0, str(Path(__file__).resolve().parent))
from collect_network import next_fee  # noqa: E402  (the registered fee rule)

FIRST, LAST = 22_000_000, 22_000_016
GENESIS_TIME, SECONDS_PER_SLOT = 1_606_824_023, 12


def get(url, body=None):
    req = Request(url, data=None if body is None else json.dumps(body).encode(),
                  headers={"Content-Type": "application/json", "User-Agent": "pointer-audit/2"})
    with urlopen(req, timeout=60) as r:
        raw = r.read()
    return json.loads(raw), hashlib.sha256(raw).hexdigest()


def rpc(endpoint, method, params):
    reply, digest = get(endpoint, dict(jsonrpc="2.0", id=1, method=method, params=params))
    if reply.get("result") is None:
        raise SystemExit(f"{endpoint} {method}: {reply.get('error')}")
    return reply["result"], digest


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--rpc", default="https://ethereum-rpc.publicnode.com")
    ap.add_argument("--second", default="https://eth.drpc.org")
    ap.add_argument("--beacon", default="https://ethereum-beacon-api.publicnode.com")
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--first", type=int, default=FIRST,
                    help="first sampled parent (registered: 22000000; amendment 3: 23000000)")
    ap.add_argument("--suffix", default="", help="appended to the output file name, e.g. _amendment3")
    args = ap.parse_args()
    first, last = args.first, args.first + (LAST - FIRST)
    for endpoint in (args.rpc, args.second):
        if int(rpc(endpoint, "eth_chainId", [])[0], 16) != 1:
            raise SystemExit(f"{endpoint} does not serve Ethereum mainnet")
    checkpoint, _ = get(f"{args.beacon}/eth/v1/beacon/states/finalized/finality_checkpoints")
    finalized_epoch = int(checkpoint["data"]["finalized"]["epoch"])

    blocks = []
    for n in range(first, last + 1):
        block, digest = rpc(args.rpc, "eth_getBlockByNumber", [hex(n), False])
        other, _ = rpc(args.second, "eth_getBlockByNumber", [hex(n), False])
        slot = (int(block["timestamp"], 16) - GENESIS_TIME) // SECONDS_PER_SLOT
        header, _ = get(f"{args.beacon}/eth/v1/beacon/headers/{slot}")
        beacon, beacon_digest = get(f"{args.beacon}/eth/v2/beacon/blocks/{slot}")
        payload = beacon["data"]["message"]["body"]["execution_payload"]
        blocks.append(dict(
            height=n, hash=block["hash"], parent_hash=block["parentHash"],
            base_fee=int(block["baseFeePerGas"], 16), gas_used=int(block["gasUsed"], 16),
            gas_limit=int(block["gasLimit"], 16), fee_recipient=block["miner"],
            response_sha256=digest,
            second_endpoint_hash_matches=other["hash"] == block["hash"],
            slot=slot, proposer_index=int(beacon["data"]["message"]["proposer_index"]),
            beacon_payload_number=int(payload["block_number"]),
            beacon_payload_hash_matches=payload["block_hash"] == block["hash"],
            beacon_canonical=header["data"]["canonical"],
            beacon_reports_finalized=bool(beacon.get("finalized")) and slot // 32 <= finalized_epoch,
            beacon_response_sha256=beacon_digest))

    checks = []
    for p, c in zip(blocks, blocks[1:]):
        parent = {"baseFeePerGas": hex(p["base_fee"]), "gasUsed": hex(p["gas_used"]),
                  "gasLimit": hex(p["gas_limit"])}
        checks.append(dict(parent=p["height"], child=c["height"], parent_link=c["parent_hash"] == p["hash"],
                           parent_over_target=p["gas_used"] > p["gas_limit"] // 2,
                           predicted_child_base_fee=next_fee(parent), observed_child_base_fee=c["base_fee"],
                           rival_present=c["parent_hash"] == p["hash"] and next_fee(parent) == c["base_fee"],
                           established=p["beacon_canonical"] and p["beacon_reports_finalized"]
                           and p["beacon_payload_hash_matches"] and p["second_endpoint_hash_matches"],
                           same_proposer=p["proposer_index"] == c["proposer_index"]))
    result = dict(rule="protocol.md, Ethereum case, verdicts 1 and 3", rpc=args.rpc, second=args.second,
                  beacon=args.beacon, finalized_epoch_at_collection=finalized_epoch,
                  blocks=blocks, checks=checks,
                  summary=dict(parents=len(checks),
                               established=sum(c["established"] for c in checks),
                               rival_present=sum(c["rival_present"] for c in checks),
                               established_without_rival=sum(c["established"] and not c["rival_present"]
                                                             for c in checks)))
    args.out.mkdir(parents=True, exist_ok=True)
    if args.suffix:
        result["heights"] = [first, last]
    (args.out / f"ethereum_blocks{args.suffix}.json").write_text(json.dumps(result, indent=1) + "\n")
    print(json.dumps(result["summary"]))


if __name__ == "__main__":
    main()
