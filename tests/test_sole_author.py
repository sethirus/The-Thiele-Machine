"""Every commit in this repository is the author's.

The people who may author a commit are the people CITATION.cff names as
authors, under their own name or the account the repository lives in.  No
commit message credits anyone else as a co-author.  A tool that helps with
the work is not an author of it and is never credited as one, and it leaves
no line about itself in a commit message.
"""
from __future__ import annotations

import os
import re
import subprocess
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
CITATION = ROOT / "CITATION.cff"


def allowed_authors() -> set[str]:
    text = CITATION.read_text(encoding="utf-8")
    pairs = re.findall(r"family-names:\s*(\S.*)\n\s*given-names:\s*(\S.*)", text)
    names = {f"{given.strip()} {family.strip()}" for family, given in pairs}
    account = re.search(r"repository-code:\s*\"?https://github\.com/([^/\"\s]+)/", text)
    if account:
        names.add(account.group(1))
    return names


def commits() -> list[tuple[str, str, str]]:
    if not (ROOT / ".git").exists():
        pytest.skip("not a git checkout, so there is no history to read")
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    out = subprocess.run(
        ["git", "log", "--format=%h%x1f%an%x1f%B%x1e"],
        cwd=ROOT, env=env, text=True, capture_output=True, check=True, timeout=10,
    ).stdout
    rows = []
    for record in out.split("\x1e"):
        if record.strip():
            short, author, message = record.strip("\n").split("\x1f", 2)
            rows.append((short, author, message))
    return rows


def test_citation_file_names_an_author() -> None:
    assert allowed_authors(), "CITATION.cff names no author"


def test_every_commit_is_authored_by_a_named_author() -> None:
    allowed = allowed_authors()
    strangers = [f"{short} is authored by {author!r}" for short, author, _ in commits() if author not in allowed]
    assert not strangers, (
        "commits authored by someone CITATION.cff does not name "
        f"(allowed: {sorted(allowed)}). Set the commit name and email to the author's "
        "before committing:\n" + "\n".join(strangers[:20])
    )


def test_no_commit_credits_a_co_author() -> None:
    allowed = {name.lower() for name in allowed_authors()}
    credited = []
    for short, _, message in commits():
        for line in message.splitlines():
            found = re.match(r"\s*co-authored-by:\s*([^<]*)", line, re.IGNORECASE)
            if found and found.group(1).strip().lower() not in allowed:
                credited.append(f"{short}: {line.strip()}")
    assert not credited, (
        "commit messages credit a co-author CITATION.cff does not name. "
        "Take the line out of the message:\n" + "\n".join(credited[:20])
    )


def test_no_commit_carries_a_tools_mark() -> None:
    """No session link, signature or advertisement from a tool that helped."""
    mark = re.compile(r"^\s*claude-session:|claude\.ai/|generated with .*claude|noreply@anthropic", re.IGNORECASE)
    marked = []
    for short, _, message in commits():
        for line in message.splitlines():
            if mark.search(line):
                marked.append(f"{short}: {line.strip()}")
    assert not marked, (
        "commit messages carry a line a tool added about itself. "
        "Take the line out of the message:\n" + "\n".join(marked[:20])
    )
