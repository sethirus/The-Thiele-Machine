"""Replay the historical refund example and optionally recheck the upstream bytes."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

SOURCES = (
    ("projectchicago/gastoken", "da37d16390f3b91ebbb7d8e7744f4bdd16b3d16a",
     "contract/GST1.sol", "986c320793da3e231933ed2b6644f897a51a47423d24c153a16cbce082c6c4ca",
     {117: "sstore(i, 1)", 142: "sstore(i, 0)"}),
    ("projectchicago/gastoken.io", "b9ff2f28338354acc1081c71fe7eaa663007f8b0",
     "index.html", "0b130341652f6e373b235bb4d98e873df74b05cbbb08d4f15dd4a3729b63f708",
     {227: "when gas prices are low", 228: "you spend", 229: "new transaction now gets a refund"}),
    ("ethereum/EIPs", "4dd743554f61b153d43112104d1d2df3217e9083",
     "EIPS/eip-3529.md", "0446476577d3ebfd307e4524b565d0868b7aa2f078911908e5383ebff1ad6f3b",
     {37: "4,800 gas", 38: "gas_used // MAX_REFUND_QUOTIENT", 41: "change its value to `5`",
      47: "(currently 15,000)"}),
)


def check(online):
    note = Path(__file__).with_name("refunds.md").read_text()
    for repo, rev, path, digest, quotes in SOURCES:
        if f"https://github.com/{repo}/blob/{rev}/{path}#L" not in note:
            raise ValueError(path)
        if online:
            data = subprocess.check_output([
                "gh", "api", "-H", "Accept: application/vnd.github.raw+json",
                f"repos/{repo}/contents/{path}?ref={rev}"])
            lines = data.decode().splitlines()
            if sha256(data).hexdigest() != digest or any(
                    quote not in lines[i-1] for i, quote in quotes.items()):
                raise ValueError(f"source mismatch in {path}")
    # One clearing credit, no other refunds. Check both sides of each cap.
    for credit, divisor, examples in (
        (15000, 2, ((29999, 15000), (30000, 15000), (30001, 15001), (60000, 45000))),
        (4800, 5, ((23999, 19200), (24000, 19200), (24001, 19201), (60000, 55200))),
    ):
        for gross, billed in examples:
            if gross - min(credit, gross // divisor) != billed:
                raise ValueError((credit, gross))
    counter = subprocess.check_output([sys.executable, "monograph/checks/ch11_counter.py"], text=True)
    if counter.splitlines()[-1] != "failures: 0":
        raise ValueError(counter)
    print("L-42")


if __name__ == "__main__":
    check("--online" in sys.argv)
