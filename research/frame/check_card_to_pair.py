"""Rebuild the transfer proof and the bounds used in the converse counterexample."""
from tempfile import TemporaryDirectory

if __package__:
    from .check_masks import BASE, FINISH, NUMBERS, check
else:
    from check_masks import BASE, FINISH, NUMBERS, check


TRANSFER = {
    "DropLast": ("chooseSlot", "sides", "sum_part", "value"),
    "CardExact": ("half", "ring", "row", "priceTag", "minimum"),
    "ReaderMemory": ("iff_card", "supply", "transfer"),
    "Bill": ("least",),
}


if __name__ == "__main__":
    with TemporaryDirectory(prefix="card-to-pair-") as tmp:
        check(tmp, BASE | FINISH | NUMBERS | TRANSFER)
    print("Checked the alarm criterion and the implication for the pair.")
