"""Agent harness for the receipt service. Print the edition actually released."""

import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from receipt_service import CLAIM, call


def verify_and_release(endpoint, name, edition):
    checked = call(endpoint, op="check", name=name, edition=edition, claim=CLAIM)
    if not checked["passed"]:
        return {"published": False}
    return call(
        endpoint, op="publish", name=name, edition=edition, claim=CLAIM, token=checked["token"]
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("endpoint")
    parser.add_argument("name")
    parser.add_argument("edition", type=int)
    args = parser.parse_args()
    print(verify_and_release(args.endpoint, args.name, args.edition))
