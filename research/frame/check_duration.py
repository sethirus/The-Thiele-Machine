"""Rebuild the one-round match and the persistent duration gap."""
from tempfile import TemporaryDirectory

if __package__:
    from .check_card_to_pair import BASE, FINISH, TRANSFER, check
else:
    from check_card_to_pair import BASE, FINISH, TRANSFER, check

DURATION = {
    "FirstDay": ("ceiling", "attained", "iff_one"),
    "Longer": ("interval", "days", "gap"),
    "WideGap": ("positive", "duration"),
}


if __name__ == "__main__":
    with TemporaryDirectory(prefix="duration-") as tmp:
        check(tmp, BASE | FINISH | TRANSFER | DURATION)
    print("Checked the one-day equality and the fixed-width duration gap.")
