"""Review 60d against versioned source lines. Use --online to refetch the full files."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from subprocess import check_output

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]

# A line number is one-based in the unmodified upstream file. Only the
# minimum fragments needed to identify the operations are kept here.
BTC = "bitcoin/bitcoin", "110183746150428e6385880c79f8c5733b1361ba"
CT = "google/certificate-transparency-go", "6b2be7508011bf6c81c13a9ec532754e77c9bc79"
ID = "paritytech/substrate", "033d4e86cc7eff0066cd376b9375f815761d653c"
RFC = "Mosaic-Software-SpA/rfc-mirror", "2a83102ea9261f3165775b4a9fd465448a2cf09a"
OTHER = "AlexMelanFromRingo/rfc-library", "4a9672c79e71f0816cffb4968f50da279d7bf910"
SOURCES = {
    "pow.cpp": (*BTC, "src/pow.cpp", {
        137: "CheckProofOfWork", 146: "bnTarget == 0", 150: "UintToArith256(hash) > bnTarget",
        151: "return false", 153: "return true"}),
    "chain.cpp": (*BTC, "src/chain.cpp", {
        131: "GetBlockProof", 143: "(~bnTarget / (bnTarget + 1)) + 1"}),
    "blockstorage.cpp": (*BTC, "src/node/blockstorage.cpp", {
        158: "pa->nChainWork > pb->nChainWork", 159: "pa->nChainWork < pb->nChainWork",
        227: " + GetBlockProof(*pindexNew)"}),
    "validation.cpp": (*BTC, "src/validation.cpp", {
        3240: "FindMostWorkChain", 3248: "setBlockIndexCandidates.rbegin()",
        3912: "CheckProofOfWork(block.GetHash()", 4167: "GetNextWorkRequired"}),
    "handlers.go": (*CT, "trillian/ctfe/handlers.go", {
        466: "verifyAddChain(", 468: "return http.StatusBadRequest",
        501: "li.rpcClient.QueueLeaf", 936: "ValidateChain(req.Chain"}),
    "cert_checker.go": (*CT, "trillian/ctfe/cert_checker.go", {
        139: "validationOpts.trustedRoots.CertPool()", 161: "cert.Verify(",
        167: "no path to root", 184: "RFC 6962"}),
    "identity.rs": (*ID, "frame/identity/src/lib.rs", {
        330: "fn set_identity", 337: "T::FieldDeposit::get()", 354: "T::BasicDeposit::get() + fd",
        356: "reserve(&sender, id.deposit - old_deposit)?", 359: "unreserve(&sender, old_deposit - id.deposit)",
        364: "insert(&sender, id)", 468: "fn clear_identity", 478: "unreserve(&sender, deposit)",
        820: "fn kill_identity", 836: "slash_reserved(&target, deposit)"}),
    "rfc9162.1": (*RFC, "mirror/rfc9162.txt", {
        875: "Minimum Acceptance Criteria", 880: "MUST reject", 884: "MUST NOT accommodate",
        2590: "different, conflicting views", 2603: "multiple clients comparing"}),
    "rfc9162.2": (*OTHER, "rfc/09000-09499/rfc9162.txt", {875: "Minimum Acceptance Criteria"}),
}


def snapshot(name, raw, sources=SOURCES):
    rows = raw.decode().splitlines()
    repo, rev, path, required = sources[name]
    lines = {}
    for n, fragment in required.items():
        if fragment not in rows[n-1]:
            raise ValueError(f"{name} line {n} lacks {fragment}")
        lines[str(n)] = rows[n-1].strip()
    return dict(link=f"https://github.com/{repo}/blob/{rev}/{path}",
                sha256=sha256(raw).hexdigest(), lines=lines)


def check_files(data, online, sources):
    if set(data) != sources.keys():
        raise ValueError("Incomplete primary-source inventory")
    for name, (repo, rev, path, expected) in sources.items():
        item = data[name]
        if (item["link"] != f"https://github.com/{repo}/blob/{rev}/{path}"
                or len(bytes.fromhex(item["sha256"])) != 32
                or set(item["lines"]) != set(map(str, expected))
                or any(fragment not in item["lines"][str(n)] for n, fragment in expected.items())):
            raise ValueError(f"Source evidence differs for {name}")
        if online:
            raw = check_output(["gh", "api", f"repos/{repo}/contents/{path}?ref={rev}",
                                "-H", "Accept: application/vnd.github.raw+json"])
            if snapshot(name, raw, sources) != item:
                raise ValueError(f"Full text differs for {name}")


def validate(data, online=False):
    check_files(data, online, SOURCES)
    if data["rfc9162.1"]["sha256"] != data["rfc9162.2"]["sha256"]:
        raise ValueError("The two RFC copies disagree")


def cases():
    # Illustrate header rejection and accumulated-work ordering in an
    # equal-context comparison. A real chain must also pass contextual rules.
    # Decoded targets with canonical encodings, nonnegative hashes.
    def valid(target, h, required, limit):
        return 0 < target <= limit and target == required and h <= target

    if ([valid(7, h, 7, 31) for h in (6, 7, 8)] != [True, True, False]
            or any(valid(t, 0, req, 31) for t, req in ((0, 0), (32, 32), (7, 8)))):
        raise ValueError("Incorrect target checks")

    def work(t):
        return (((1 << 256) - 1 - t) // (t+1)) + 1

    for t in (1, 7, 11, 255, 2**224 - 1):
        if work(t) != (1 << 256) // (t+1):
            raise ValueError("Incorrect block work")
    if not work(7) > 2*work(31):
        raise ValueError("Work and height are distinct")
    # Two equal-size statements cannot both describe the same tree if
    # their root commitments differ. Different sizes need a different test.
    def conflict(a, b):
        return a[:2] == b[:2] and a[2] != b[2]

    head = ("log A", 12, "x")
    other = [head, ("log A", 12, "y"), ("log B", 12, "y"), ("log A", 13, "y")]
    if [conflict(head, q) for q in other] != [False, True, False, False]:
        raise ValueError("Scope of conflicting views")
    # One registration, no subaccounts, fees or judgements. All amounts
    # are illustrative and the currency is assumed to honor reservations.
    for basic in range(1, 5):
        for field in range(1, 5):
            for old in range(5):
                for new in range(5):
                    held = basic + field*old
                    due = basic + field*new
                    increase, release = max(0, due-held), max(0, held-due)
                    if held + increase - release != due or increase * release:
                        raise ValueError("Deposit changes on replacement")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--online", action="store_true")
    args = parser.parse_args()
    validate(json.loads((HERE / "passages.json").read_text()), args.online)
    cases()
    text = (ROOT / "monograph/monograph.tex").read_text()
    ledger = next(line for line in text.splitlines() if line.startswith("60d."))
    for part in ("Bitcoin", "admission rules", "deposit held", "the reading is mine"):
        if part not in ledger:
            raise ValueError("Revisit the reading of 60d")
    if "Those would be different arrangements again." not in text:
        raise ValueError("Revisit the prospective arrangements in Chapter 18")
    print("Checked passage records and boundary examples for L-60d.")


if __name__ == "__main__":
    main()
