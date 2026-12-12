"""The printed claim ledger, the proof map and the proofs must agree.

Every ledger row has a proof-map row with the same unique ID, claim and kind;
every proof-map row has a ledger row; every Gallina name a proof-map row cites
is declared in the file it names.  A row marked shown must cite at least one
Gallina name.
"""
from __future__ import annotations

import re
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
TEX = ROOT / "monograph" / "monograph.tex"
MAP = ROOT / "monograph" / "checks" / "proof_map.md"

DECL = r"(?:Theorem|Lemma|Corollary|Proposition|Fact|Remark|Example|Definition|Fixpoint|Inductive|Record|CoFixpoint|Instance|Axiom|Parameter)"


def _norm(s: str) -> str:
    acute = {"a": "á", "e": "é", "i": "í", "o": "ó", "u": "ú", "y": "ý", "E": "É"}
    s = re.sub(r"\\'\{?([aeiouyE])\}?", lambda m: acute[m.group(1)], s)
    caron = {"c": "č", "l": "ľ", "s": "š", "z": "ž", "C": "Č", "S": "Š", "Z": "Ž"}
    s = re.sub(r"\\v\{([clszCSZ])\}", lambda m: caron[m.group(1)], s)
    s = s.replace("``", '"').replace("''", '"').replace("`", "'")
    umlaut = {"a": "ä", "o": "ö", "u": "ü", "e": "ë", "i": "ï", "A": "Ä", "O": "Ö", "U": "Ü"}
    s = re.sub(r"\\\"\{?([aeiouAEIOU])\}?", lambda m: umlaut[m.group(1)], s)
    s = s.replace("{,}", ",").replace("---", "—").replace("--", "–")
    s = re.sub(r"\\emph\{([^}]*)\}", r"\1", s)
    s = re.sub(r"\\textbf\{([^}]*)\}", r"\1", s)
    s = s.replace(r"\par\smallskip", " ")
    s = s.replace("\\&", "&").replace("\\%", "%").replace("\\_", "_").replace("~", " ")
    s = re.sub(r"\$([^$]*)\$", r"\1", s)
    return re.sub(r"\s+", " ", s).strip().rstrip(".")


def ledger_rows() -> list[tuple[str, str, str, str]]:
    text = TEX.read_text(encoding="utf-8")
    start = text.index(r"\label{read:ledger}")
    block = text[start:]
    block = block[block.index("\\begin{longtable}"): block.index("\\end{longtable}")]
    rows = []
    for line in block.splitlines():
        line = line.strip()
        if not line.endswith("\\\\") or "\\textbf{Claim}" in line or line.startswith("\\"):
            continue
        cells = [c.strip() for c in line[:-2].split(" & ")]
        if len(cells) != 3:
            continue
        row_id, sep, claim = cells[0].partition(r".\enspace ")
        assert sep and re.fullmatch(r"[A-Za-z0-9]+", row_id), f"missing ledger ID: {cells[0][:90]}"
        rows.append((row_id, _norm(claim), _norm(cells[1]), _norm(cells[2])))
    return rows


def map_rows() -> list[dict[str, str]]:
    rows = []
    for line in MAP.read_text(encoding="utf-8").splitlines():
        if not line.startswith("| ") or line.startswith("| #") or line.startswith("|---"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 7:
            continue
        rows.append(dict(zip(["id", "ch", "claim", "kind", "python", "gallina", "status"], cells)))
    return rows


def test_ledger_and_map_have_the_same_rows() -> None:
    ledger = ledger_rows()
    themap = map_rows()
    assert len(ledger) > 100, "ledger table not found or too small"
    for name, ids in (("manuscript", [row[0] for row in ledger]),
                      ("proof map", [row["id"] for row in themap])):
        seen = set()
        for row_id in ids:
            assert row_id not in seen, f"duplicate ID {row_id} in {name}"
            seen.add(row_id)
    by_id = {r["id"]: (_norm(r["claim"]), _norm(r["kind"]), _norm(r["ch"])) for r in themap}
    assert {row_id: (claim, kind, chapter) for row_id, claim, kind, chapter in ledger} == by_id


def _cited(gallina: str) -> list[tuple[list[str], str]]:
    out = []
    for m in re.finditer(r"([^();]+?)\s*\(([^()]*\.v)\)", gallina):
        names = [n.strip() for n in re.split(r",|\band\b", m.group(1)) if re.fullmatch(r"[A-Za-z_][\w']*", n.strip())]
        out.append((names, m.group(2).strip()))
    return out


@pytest.mark.parametrize("row", map_rows(), ids=lambda r: r["id"])
def test_every_cited_gallina_name_is_declared(row: dict[str, str]) -> None:
    kind = row["kind"].lower()
    cited = _cited(row["gallina"])
    if kind.startswith("shown"):
        assert cited, f"row {row['id']} is marked shown but cites no Gallina theorem"
    for names, rel in cited:
        path = ROOT / rel
        if not path.exists():
            path = ROOT / "monograph" / rel
        assert path.exists(), f"row {row['id']} cites missing file {rel}"
        src = path.read_text(encoding="utf-8", errors="ignore")
        for name in names:
            assert re.search(DECL + r"\s+" + re.escape(name) + r"\b", src), (
                f"row {row['id']}: {name} is not declared in {rel}"
            )
