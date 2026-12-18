"""Render open obligations without changing their scope, track or evidence."""
from collections import Counter
from html import escape
from pathlib import Path
import re
from string import Template
import subprocess

from scripts import check_closure as gate

# Display labels only. Keep the complete source under each heading, including
# nested references in \kind and every clause after the first sentence.
REMARKS = {
    "pt-every": "Scott’s order of truth values",
    "turing": "The configuration and its next move",
    "run-count": "Which assumptions about the world enter the count?",
    "grouping": "When does a grouping stay sound if the question changes?",
    "copy-not-system": "How far the five model comparisons apply",
    "measurement": "The proposed link with physical measurement",
    "wall-prior": "The zero-mark result of Li, Tromp and Vitányi",
    "staircase": "The first price lists",
    "last-penny-reading": "Trading one penny of room for marks on taller trees",
    "tree-pace-reading": "When the strip bound can be attained on trees",
    "rounding-reading": "Integer wavelets and the rounding experiments",
}
CHECKS = {
    "Definition": "Check the objects, allowed operations, units, edge cases and uses across editions.",
    "Belief": "Keep the author’s label visible. Check that no proof silently relies on it.",
    "Assumption": "Name where it enters and which results depend on it. Check any physical claims separately.",
    "Citation": "Check the primary source, version, passage, hypotheses and attribution. Separate the author’s interpretation.",
    "Thesis": "State the test and what would refute it. Keep the original and revised predictions distinct.",
    "System study": "Check the protocol, sample, exclusions and contrary results. Replay the registered data.",
    "Experiment": "Specify predictions, controls and uncertainty in advance. Preserve raw measurements.",
    "Independent review": "Match assumptions against dated primary results and obtain independent verification.",
}


def origin(key):
    return "Printed" if key.startswith("X:") else "Ledger" if key.startswith("L-") else "Task"


def title(key, scope):
    if origin(key) == "Ledger":
        return scope.split("|")[3].strip()
    match = re.match(r"\\begin\{[a-z]+\}\s*\[([^\]]+)\]", scope)
    if match:
        return match[1].replace("--", "–").replace("$3^h$", "3ʰ")
    anchor = key.rsplit(":", 1)[-1]
    return REMARKS.get(anchor, anchor.replace("-", " ").capitalize())


def review_type(key, item):
    if item.track != "Evidence":
        return item.track
    if key == "ADVANCE":
        return "Independent review"
    if key in ("BATH", "WORLD", "RULER"):
        return "Experiment"
    if origin(key) == "Task":
        return "System study"
    if origin(key) == "Ledger":
        tag = item.scope.split("|")[4].strip()
    else:
        match = re.search(r"\\kind\{(\w+)", item.scope)
        tag = match[1] if match else ""
        if not tag and item.scope.startswith(r"\begin{definition}"):
            tag = "chosen"
    return {"chosen": "Definition", "belief": "Belief", "assumed": "Assumption",
            "thesis": "Thesis", "cited": "Citation"}.get(tag.split(" ")[0].strip(";,"), "Evidence")


# Route by the work still needed. These labels have no role in sign-off.
# New named tasks must be classified explicitly before the view counts
# them as something one person can do at a desk.
WORK = {
    "Proof and document checks": {
        "T35-DIST", "T35-ROOM", "MARK-DATA", "BRANCH", "ALG-CHAIN", "TOUR",
        "BORROW", "WIRES", "HEAT", "COVERAGE", "PAPERS", "CAMERA", "PAPER-CLOCKS", "JOINT-TEST", "RATE-LIMIT",
        "ROOT", "ROOT-PARTS", "ROOT-LINK",
    },
    "Open mathematics": {
        "TREE-SLOT", "TREE-REACH", "TREE-CLEAN", "MARK-BLOCK",
        "MARK-SPEED", "DESK-GROWTH", "DESK-RESERVE", "TREE-GENERAL", "MIX", "ALG-TREE",
        "ROOT-LEAN", "ROOT-STRIP", "ROOT-TREE", "ROOT-MIX", "ROOT-MEMORY",
        "ROOT-RESERVOIR", "ROOT-ALARM",
    },
    "Computer experiment": {"POLICIES"},
    "Outside records": {"MONITOR", "PRICE"},
    "Physical tests": {"BATH", "WORLD", "RULER"},
    "Independent verification": {"ADVANCE", "RESERVOIR-READ", "BREAKTHROUGH"},
}


def work_needed(key, item):
    if item.track == "Delivery":
        return "Publication checks"
    if origin(key) != "Task":
        if review_type(key, item) == "Citation":
            return "Primary sources"
        if review_type(key, item) == "Thesis":
            return "Physical tests"
        return "Proof and document checks"
    return next((name for name, keys in WORK.items() if key in keys), "Needs assessment")


def entry(key, item, url, sources):
    category = review_type(key, item)
    work = work_needed(key, item)
    source = sources[item.source]
    pos = source.find(item.scope)
    line = f"#L{source.count(chr(10), 0, pos)+1}" if pos >= 0 else ""
    link = escape(url + item.source + line)
    text = escape(item.scope)
    if origin(key) == "Task":
        content = f"<p>{text}</p>"
    else:
        heading = escape(title(key, item.scope))
        content = f"<details><summary>{heading}</summary><pre>{text}</pre></details>"
    help_text = f"<p>{CHECKS[category]}</p>" if category in CHECKS else ""
    return (f'<article data-track="{item.track}" data-source="{origin(key)}" data-review="{category}" data-work="{work}">'
            f'<strong>{escape(key)}</strong> · {category} · {work}{content}{help_text}'
            f'<a href="{link}">{escape(item.source)}{line}</a></article>')


def render():
    items = gate.inventory(gate.ROOT)
    gate.validate(gate.ROOT, items, gate.REVIEWS)
    gone = gate.withdrawn(gate.ROOT, items)
    rows = [(k, i) for k, i in items.items() if k not in gate.REVIEWS and k not in gone]
    sources = {path: (gate.ROOT / path).read_text(encoding="utf-8")
               for path in {i.source for _, i in rows}}
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=gate.ROOT, text=True).strip()
    dirty = subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=no"],
                                    cwd=gate.ROOT, text=True)
    url = f"https://github.com/sethirus/The-Thiele-Machine/blob/{revision}/"
    table, sections = [], []
    for track in ("Proof", "Evidence", "Delivery"):
        counts = Counter(origin(k) for k, i in rows if i.track == track)
        numbers = [counts["Task"], counts["Ledger"], counts["Printed"], sum(counts.values())]
        table.append(f"<tr><td>{track}</td>" + "".join(f"<td>{n}</td>" for n in numbers) + "</tr>")
    for group, name in (("Task", "Named tasks"), ("Ledger", "Claim Ledger"), ("Printed", "Printed statements")):
        for track in ("Proof", "Evidence", "Delivery"):
            batch = [entry(k, i, url, sources) for k, i in rows if origin(k) == group and i.track == track]
            if batch:
                sections.append(f"<section><h2>{name} · {track} ({len(batch)})</h2>"
                                + "\n".join(batch) + "</section>")
    categories = Counter(review_type(k, i) for k, i in rows)
    options = "".join(f'<option value="{c}">{c} ({n})</option>' for c, n in sorted(categories.items()))
    work_counts = Counter(work_needed(k, i) for k, i in rows)
    work_options = "".join(f'<option value="{c}">{c} ({n})</option>'
                           for c, n in sorted(work_counts.items()))
    template = Template(Path(__file__).with_suffix(".html").read_text(encoding="utf-8"))
    return template.substitute(
        total=len(items), pending=len(rows), registered=len(gate.REVIEWS), options=options, work_options=work_options,
        revision=revision[:7], index=url + gate.INDEX, table="\n".join(table),
        note="Local changes present. Links point to the committed copy." if dirty else "",
        sections="\n".join(sections))


if __name__ == "__main__":
    print(render())
