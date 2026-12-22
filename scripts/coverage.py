"""Claim coverage for the book: every claim-bearing sentence has an ID.

A sentence is a candidate when it carries a digit or one of the words in
WORDS. The book is read in print order, following \\input files (not the
figure files), and split into units: the opening pages from the table of
contents on (front), the chapters 0 to 23, the appendices A to H and the
Sources (sources). The companion volume, Workings, follows in the same way:
W-front, its two parts W1 and W2, and W-sources. The research notes
(research/**/*.md) follow, one unit per note, named notes/<path>; fenced code is skipped and each table row is
read on its own. Each unit has a record in docs/coverage/<unit>.tsv with
one line per candidate:

    key <TAB> ids <TAB> note

The key is the first 12 hex digits of the SHA-256 of the sentence with
TeX commands and spacing normalized. ``ids`` is either a comma-separated
list of register keys (ledger rows as L-<ID>, statements as X:..., named
tasks) that carry the claim, or ``story`` for a sentence that asserts
nothing checkable (narrative, a question, an instruction, a figure of
speech, a pointer to elsewhere). The note says briefly why.

    python3 -m scripts.coverage --sheets DIR   write one worksheet a unit
    python3 -m scripts.coverage                check every record

A changed sentence gets a new key, so the check fails until it is read
again. A link to an ID says the claim is in that ID's scope; it does not
review it.
"""
import argparse
import ast
from collections import Counter
import math
from hashlib import sha256
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
BOOK = ROOT / "monograph"
RECORDS = ROOT / "docs/coverage"
WORDS = re.compile(r"\b(every|at least|at most|exactly|fewest|no fewer|minimum|least|optimal|"
                   r"impossible|always|never|cannot|can't|proves?|proved)\b", re.I)
APPENDICES = "ABCDEFGH"
# Each volume is walked in print order; its units carry this prefix.
VOLUMES = (("monograph.tex", ""), ("workings.tex", "W"))


ALLOWED = {"abs": abs, "min": min, "max": max, "round": round, "sum": sum, "math": math}


def arithmetic(expression):
    """Evaluate a plain arithmetic claim; only numbers, operators and ALLOWED."""
    tree = ast.parse(expression, mode="eval")
    for node in ast.walk(tree):
        if isinstance(node, ast.Attribute):
            if not (isinstance(node.value, ast.Name) and node.value.id == "math"
                    and node.attr in {"factorial", "comb", "log2", "sqrt", "log", "exp"}):
                return False
        elif isinstance(node, ast.Name):
            if node.id not in ALLOWED:
                return False
        elif not isinstance(node, (ast.Expression, ast.BinOp, ast.UnaryOp, ast.Compare, ast.Call,
                                   ast.Constant, ast.operator, ast.unaryop, ast.cmpop, ast.Load,
                                   ast.BoolOp, ast.boolop, ast.Tuple, ast.List)):
            return False
    return eval(compile(tree, "<claim>", "eval"), {"__builtins__": {}}, ALLOWED) is True


def valid(ids, inventory_keys):
    """Return a problem with an ids field, or None."""
    if ids == "story":
        return None
    if ids.startswith("check:"):
        try:
            return None if arithmetic(ids[6:]) else f"arithmetic fails: {ids[6:]}"
        except Exception as error:  # a malformed claim is a problem, not a crash
            return f"arithmetic unreadable: {ids[6:]} ({error})"
    unknown = [i for i in ids.split(",") if i not in inventory_keys]
    return f"unknown IDs {unknown}" if unknown else None


def lines():
    """Yield (unit, file, line number, text) in print order."""
    unit = None
    sections = 0
    appendix = False

    def walk(path, prefix):
        nonlocal unit, sections, appendix
        for number, raw in enumerate(path.read_text(encoding="utf-8").split("\n"), 1):
            text = re.sub(r"(?<!\\)%.*", "", raw)
            if path.name in dict(VOLUMES):
                if "\\tableofcontents" in text and unit is None:
                    unit = prefix + ("-" if prefix else "") + "front"
                if "\\appendix" in text:
                    appendix, sections = True, 0
                if re.search(r"\\section\*\{Sources\}", text):
                    unit = prefix + ("-" if prefix else "") + "sources"
                if re.search(r"\\section\{", text) and not text.lstrip().startswith("\\section*"):
                    if prefix:
                        unit = prefix + str(sections + 1)
                    else:
                        unit = APPENDICES[sections] if appendix else str(sections)
                    sections += 1
            found = re.search(r"\\input\{([^}]+)\}", text)
            if found and not found.group(1).startswith("figs/"):
                name = found.group(1)
                child = BOOK / (name if name.endswith(".tex") else name + ".tex")
                if child.exists():
                    yield from walk(child, prefix)
                    continue
            if unit is not None:
                yield unit, path.name, number, text

    for volume, prefix in VOLUMES:
        unit, sections, appendix = None, 0, False
        yield from walk(BOOK / volume, prefix)
    for note in sorted((ROOT / "research").rglob("*.md")):
        unit = "notes/" + note.relative_to(ROOT).as_posix()
        fenced = False
        for number, raw in enumerate(note.read_text(encoding="utf-8").split("\n"), 1):
            if raw.lstrip().startswith("```"):
                fenced = not fenced
                yield unit, note.name, number, ""
                continue
            if fenced:
                continue
            if raw.lstrip().startswith("|"):
                yield unit, note.name, number, ""
                yield unit, note.name, number, raw
                yield unit, note.name, number, ""
            else:
                yield unit, note.name, number, raw


def normal(sentence):
    return " ".join(sentence.split())


def key(sentence):
    return sha256(normal(sentence).encode()).hexdigest()[:12]


def candidates():
    """Yield (unit, file, first line, key, sentence, ledger ID or None).

    Sentences are split within paragraphs. A paragraph that opens with a
    printed ledger ID, as in ``T35.\\enspace``, carries that ID.
    """
    paragraph, start, current = [], None, None
    for unit, name, number, text in lines():
        row = re.match(r"[A-Z]*[0-9]+[a-z]*\.\\enspace", text)
        if (unit, name) != current or not text.strip() or row:
            yield from split(current, start, paragraph)
            paragraph, current = [], (unit, name)
            if not text.strip():
                continue
        if not paragraph:
            start = number
        paragraph.append(text)
    yield from split(current, start, paragraph)


SEEN = Counter()


def split(current, start, paragraph):
    if not current or not paragraph:
        return
    unit, name = current
    body = " ".join(paragraph)
    label = re.match(r"([A-Z]*[0-9]+[a-z]*)\.\\enspace", body.lstrip())
    label = label.group(1) if label else None
    for sentence in re.split(r"(?<=[.!?])\s+", body):
        sentence = normal(sentence)
        if len(sentence) <= 20 or sentence.startswith("\\") and " " not in sentence:
            continue
        if re.search(r"\d", sentence) or WORDS.search(sentence):
            k = key(sentence)
            SEEN[(unit, k)] += 1
            n = SEEN[(unit, k)]
            # Repeated sentences in one unit get distinct keys by occurrence.
            yield unit, name, start, (k if n == 1 else f"{k}.{n}"), sentence, label


def units():
    SEEN.clear()
    table = {}
    for unit, name, start, k, sentence, label in candidates():
        table.setdefault(unit, []).append((name, start, k, sentence, label))
    return table


def check(inventory_keys):
    problems = []
    table = units()
    for unit, rows in table.items():
        record = RECORDS / f"{unit}.tsv"
        if not record.exists():
            problems.append(f"{unit}: no record")
            continue
        mapped = {}
        for number, line in enumerate(record.read_text(encoding="utf-8").splitlines(), 1):
            if not line.strip() or line.startswith("#"):
                continue
            parts = line.split("\t")
            if len(parts) != 3 or not parts[2].strip():
                problems.append(f"{unit}:{number}: need key, ids and a note")
                continue
            k, ids, _ = parts
            if k in mapped:
                problems.append(f"{unit}:{number}: {k} twice")
            mapped[k] = ids
            problem = valid(ids, inventory_keys)
            if problem:
                problems.append(f"{unit}:{number}: {problem}")
        wanted = {row[2] for row in rows}
        for k in sorted(wanted - mapped.keys()):
            problems.append(f"{unit}: sentence {k} not read")
        for k in sorted(mapped.keys() - wanted):
            problems.append(f"{unit}: {k} is no longer in the book")
    for record in RECORDS.rglob("*.tsv"):
        if record.relative_to(RECORDS).as_posix()[:-4] not in table:
            problems.append(f"{record.name}: no such unit")
    return problems


def sheets(folder):
    folder.mkdir(parents=True, exist_ok=True)
    for unit, rows in units().items():
        (folder / f"{unit}.txt").parent.mkdir(parents=True, exist_ok=True)
        with (folder / f"{unit}.txt").open("w", encoding="utf-8") as out:
            for name, start, k, sentence, label in rows:
                out.write(f"{k}\t{name}:{start}\t{label or '-'}\t{sentence}\n")


def merge(folder, inventory_keys):
    """Write records from reader output in folder, checked line by line.

    A reader file must list exactly the unit's keys in order. Lines marked
    UNCOVERED are kept out of the record and printed, so the check stays
    red until each is resolved.
    """
    table = units()
    for result in sorted(folder.rglob("*.tsv")):
        unit = result.relative_to(folder).as_posix()[:-4]
        rows = table[unit]
        lines = [line.split("\t") for line in result.read_text(encoding="utf-8").splitlines() if line.strip()]
        keys = [row[2] for row in rows]
        if [line[0] for line in lines] != keys:
            raise ValueError(f"{unit}: reader keys do not match the unit")
        kept, open_ = [], []
        for (k, ids, note), row in zip(lines, rows):
            ids = ids.strip()
            if ids == "UNCOVERED":
                open_.append((k, row[3], note))
                continue
            problem = valid(ids, inventory_keys)
            if problem:
                raise ValueError(f"{unit}: {k} {problem}")
            kept.append(f"{k}\t{ids}\t{note.strip()}")
        (RECORDS / f"{unit}.tsv").parent.mkdir(parents=True, exist_ok=True)
        (RECORDS / f"{unit}.tsv").write_text("\n".join(kept) + "\n", encoding="utf-8")
        for k, sentence, note in open_:
            print(f"{unit}\t{k}\tUNCOVERED\t{note}\t{sentence}")


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--sheets", type=Path)
    parser.add_argument("--merge", type=Path)
    args = parser.parse_args()
    if args.sheets:
        sheets(args.sheets)
        return
    sys.path.insert(0, str(ROOT / "scripts"))
    import check_closure as gate
    if args.merge:
        merge(args.merge, set(gate.inventory(ROOT)))
        return
    problems = check(set(gate.inventory(ROOT)))
    for problem in problems[:50]:
        print(problem)
    total = sum(len(rows) for rows in units().values())
    print(f"{total} candidate sentences, {len(problems)} problems")
    sys.exit(1 if problems else 0)


if __name__ == "__main__":
    main()
