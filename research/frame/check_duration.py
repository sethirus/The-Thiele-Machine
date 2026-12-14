"""Rebuild the one-round match and the persistent duration gap."""
from tempfile import TemporaryDirectory

if __package__:
    from .check_card_to_pair import BASE, FINISH, NUMBERS, TRANSFER, check
else:
    from check_card_to_pair import BASE, FINISH, NUMBERS, TRANSFER, check

DURATION = {
    "FirstDay": ("ceiling", "attained", "iff_one"),
    "ProxyCard": ("score", "copy"),
    "Longer": ("interval", "days", "gap"),
    "WideGap": ("positive", "duration"),
    "Summer": ("chance", "reader", "memory"),
}


if __name__ == "__main__":
    with TemporaryDirectory(prefix="duration-") as tmp:
        check(tmp, BASE | FINISH | NUMBERS | TRANSFER | DURATION)
    print("Checked the one-day equality and the fixed-width duration gap.")
