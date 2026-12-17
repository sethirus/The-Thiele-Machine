"""Review ledger row 3a against the texts it names. Use --online to fetch them again.

Exit status 0: every clause of the row is settled. 2: the record holds and clauses remain open.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from subprocess import CalledProcessError, check_output
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
READ_ON = "2026-12-17"
LEDGER = "monograph/checks/proof_map.md"
BOOK = "monograph/monograph.tex"
VERDICTS = ("supported", "supported with qualification", "not supported as written", "not verified")
LIMIT = 120  # longest fragment kept from any source

GH = "https://github.com/"
KY = GH + "kylehg/church-turing/blob/0cbb0a49636612ad8efd71d41677ef19fb9b2cf1/reading/"
UDS = GH + "uds-psl/coq-library-undecidability/blob/8880e198bdc44cba1bd901f1fee701a95fc440ae/theories/"

# Per source: stable link, SHA-256 of the fetched file, and for each
# statement relied on its location and a few identifying words.
SOURCES = {
    "turing1937": (KY + "computability-and-lambda-definability.pdf",
                   "20cb138b28a1ed1f9864ed41add3ec17d105b7ca11d09ef37804a4ee7f3e7701", {
        "T37.aim": ("p. 153, first paragraph", "identical with the λ-definable"),
        "T37.route": ("p. 153, first paragraph", "every computable function is general recursive"),
        "T37.kleene": ("p. 153, first paragraph and footnote 4", "already available proof"),
        "T37.church": ("p. 153, last paragraph", "Church's calculus"),
        "T37.subst": ("p. 154, clause (ii)", "substituting Y for V"),
        "T37.total": ("pp. 154–155, end of section 1", "taking natural numbers as values"),
        "T37.sequence": ("p. 160, section 4", "figures before the first 0"),
        "T37.informal": ("p. 161, after the table", "No attempt is being made to give a formal proof"),
        "T37.recursive": ("p. 161, section 5", "is general recursive")}),
    "turing1936": (KY + "on-computable-numbers-with-an-application-to-the-entscheidungsproblem.pdf",
                   "a126650c315e998ba96ea8248a60bde0afe60fec3e810acfc2b6c70d3b0e9f36", {
        "T36.intro": ("p. 231", "outlined in an appendix"),
        "T36.outline": ("p. 263, appendix, added 28 August 1936", "proved below in outline"),
        "T36.every": ("p. 264", "will eventually be")}),
    "church1936": (GH + "smallyunet/valuable-paper-backup/blob/1ca213cab149a7c892248c4c508ebda29de8fd55/"
                   "%5BAuthor%5D%20A.lonzo.Church/An%20Unsolvable%20Problem%20of%20Elementary%20Number%20Theory.pdf",
                   "3e683416eaeb934d0a8daee9739f0211ba395e6e0973ac24c2b9588c330a7c25", {
        "C36.joint": ("p. 346, footnote", "due jointly to the present author"),
        "C36.subst": ("p. 347", "result of substituting N"),
        "C36.conv": ("p. 347", "is called a conversion"),
        "C36.total": ("p. 348", "contained in the class of positive integers")}),
    "coq_equivalence": (UDS + "Synthetic/Models_Equivalent.v",
                        "2d512d859c0198e29fb2bc0becebaf8350605bf7f1f9dd03e89686ced9303403", {
        "CQ.equiv": ("lines 23–31", "Theorem equivalence {k} (R : Vector.t nat k -> nat -> Prop)")}),
    "coq_registers": (UDS + "MinskyMachines/MM.v",
                      "c84bac84d1fc8075977fc7900fe009bef17b07e207c79ce0a8961a3a3bcce70a", {
        "CQ.mm": ("lines 23–27", "DEC x k : decrement register x by 1"),
        "CQ.state": ("line 51", "mm_state := (nat*vec nat n)")}),
    "coq_tape": (UDS + "TM/TM.v",
                 "877239a833ae1669fbfe3ace21afe1985a9a02a31cc0b08ae64a9bce3f59920b", {
        "CQ.tm": ("lines 159–166", "TM_computable {k} (R : Vector.t nat k -> nat -> Prop)")}),
    "coq_terms": (UDS + "L/L.v",
                  "bad0fcf3799662793ffdc3590c8962341c2c2da61c80c14d5b57ba47ee81b39b", {
        "CQ.l": ("lines 43–46", "L_computable {k} (R : Vector.t nat k -> nat -> Prop)")}),
    "copeland": ("https://plato.stanford.edu/archives/spr2024/entries/church-turing/",
                 "a7799e8f69a63541f2ccc06859d65d703839d03f78758a9856d6c93e42624479", {
        "SEP.registers": ("section 4.1, The inductive and equivalence arguments", "register machines (Shepherdson")}),
    "shepherdson1963": ("https://www.cs.cmu.edu/~15455/resources/ShepherdsonSturgis1963.pdf",
                        "85de10dd5cae672dff65e5f41666e0d414daa5f9c106ceeed6ca851436b96e72", {
        "SS.converse": ("p. 217, section 1", "all functions computable by any finite, discrete, deterministic device supplied with unlimited storage are"),
        "SS.economy": ("p. 218, section 1", "we do not. discuss questions of economy in programming; our aim is to show as simply as possible"),
        "SS.machine": ("p. 219, section 2", "P(n): add 1 to the number in register n"),
        "SS.runs": ("p. 222, section 3", "is undefined t h e m a c h i n e will n o t s t o p"),
        "SS.proved": ("p. 223, section 3", "This completes the proof that all partial recursivc functions are computable by the U R M"),
        "SS.tape": ("p. 235, result 9.1", "is u n d e f i n e d the m a c h i n e w i l l not stop"),
        "SS.marks": ("p. 235, after result 9.1", "then all partial recursive functions of natural numbers are c o m p u t a b l e on a Turing machine")}),
    "book": (BOOK, None, {
        "BOOK.ss": ("Sources, Chapter 1", "J. C. Shepherdson and H. E. Sturgis (1963)"),
        "BOOK.t37": ("Sources, Chapter 1", "Alan M. Turing (1937)")}),
}
# Papers named in the row and not read. A review that cites one of these stays open.
UNREAD = {}

# The match table. Each part of the row has a verdict. Joined in order the
# parts must reproduce the row, so an edited row no longer matches.
ROWS = {
    "reviewed": ("65c332996ee31f2952837c797be1fcb01b7b1617f17729a2ddbba03fdc89dcce", {
        "c1": "supported with qualification", "c2": "supported with qualification",
        "c3": "supported with qualification", "c4": "supported with qualification",
        "e1": "supported with qualification", "e2": "supported with qualification",
        "e3": "not supported as written", "e4": "supported"}),
    "replacement": ("f90295934ef2a6a70d859fd2c81852f86e9c9eaaca99379300aadd258246e3ab", {
        "c1": "supported with qualification", "c2": "supported with qualification",
        "c3": "supported with qualification", "c4": "supported with qualification",
        "r1": "supported", "r2": "supported", "r3": "supported", "r4": "supported",
        "r5": "supported with qualification"}),
}
PASSAGES = {"B1": "supported with qualification", "B2": "not supported as written", "B3": "supported with qualification",
            "B4": "supported", "B5": "supported with qualification", "B6": "supported"}


def fail(message):
    raise ValueError(message)


def check_sources(data):
    sources = data["sources"]
    if set(sources) != SOURCES.keys() | UNREAD.keys():
        fail("Incomplete source inventory")
    for name, (link, digest, marks) in SOURCES.items():
        item = sources[name]
        if item["link"] != link or item["sha256"] != digest or not item["read"] or not item["version"]:
            fail(f"Source record differs for {name}")
        if set(item["statements"]) != set(marks):
            fail(f"Statements differ for {name}")
        for key, (where, words) in marks.items():
            entry = item["statements"][key]
            if entry["where"] != where or words not in entry["fragment"] or len(entry["fragment"]) > LIMIT:
                fail(f"Passage {key} differs")
    for name, link in UNREAD.items():
        item = sources[name]
        if item["read"] is not False or item["link"] != link or item["statements"] or not item["reason"]:
            fail(f"{name} is recorded as unread")


def check_part(part, verdict, known):
    cited = part["statements"]
    if part["verdict"] != verdict or verdict not in VERDICTS or not part["note"]:
        fail(f"Verdict for {part['id']} differs")
    if not set(cited) <= known or not set(part["unread"]) <= UNREAD.keys():
        fail(f"{part['id']} cites a passage outside the record")
    if not cited:
        fail(f"{part['id']} cites nothing")
    # A sentence resting on an unread paper can have no other verdict.
    if bool(part["unread"]) != (verdict == "not verified"):
        fail(f"{part['id']} misstates what was read")


def check_rows(data):
    known = {key for _, _, marks in SOURCES.values() for key in marks}
    if set(data["rows"]) != ROWS.keys():
        fail("Both the reviewed row and its replacement are required")
    for label, (digest, verdicts) in ROWS.items():
        row = data["rows"][label]
        parts = row["claim"] + row["evidence"]
        text = (row["prefix"] + " ".join(p["text"] for p in row["claim"]) + row["middle"]
                + " ".join(p["text"] for p in row["evidence"]) + row["suffix"])
        if text != row["text"] or sha256(text.encode()).hexdigest() != digest or row["sha256"] != digest:
            fail(f"The {label} row no longer matches its parts")
        if [p["id"] for p in parts] != list(verdicts):
            fail(f"The {label} match table is incomplete")
        for part in parts:
            check_part(part, verdicts[part["id"]], known)
    if "not supported as written" in ROWS["replacement"][1].values():
        fail("The replacement repeats an unsupported sentence")
    passages = {p["id"]: p for p in data["book"]}
    if set(passages) != PASSAGES.keys():
        fail("Book passages differ")
    for key, verdict in PASSAGES.items():
        entry = passages[key]
        if entry["verdict"] != verdict or not set(entry["statements"]) <= known or not entry["statements"]:
            fail(f"Book passage {key} differs")
        if (verdict == "not supported as written") != ("replacement" in entry):
            fail(f"Book passage {key} needs exactly one replacement when unsupported")


def validate(data):
    if data["obligation"] != "L-3a" or data["read_on"] != READ_ON or data["ledger"] != LEDGER:
        fail("Wrong obligation, date or ledger")
    check_sources(data)
    check_rows(data)


def open_clauses(data, label):
    row = data["rows"][label]
    return [p["id"] for p in row["claim"] + row["evidence"]
            if p["verdict"] in ("not verified", "not supported as written")]


def check_ledger(data, ledger):
    """Return which recorded row the ledger now prints."""
    found = [line for line in ledger.splitlines() if line.startswith("| 3a |")]
    if len(found) != 1:
        fail("Row 3a is missing or repeated")
    for label, row in data["rows"].items():
        if row["text"] == found[0]:
            return label
    fail("Row 3a changed: read it against the sources again")


def check_book(data, book):
    for key, (_, words) in SOURCES["book"][2].items():
        if words not in book or data["sources"]["book"]["statements"][key]["fragment"] not in book:
            fail(f"Sources entry {key} is missing from the book")
    for entry in data["book"]:
        if entry["text"] not in book and entry.get("replacement", entry["text"]) not in book:
            fail(f"Book passage {entry['id']} changed: read it against the sources again")


def convention():
    # Turing (1937, p. 160) prints f(0) ones, a zero, f(1) ones, a zero and
    # so on. If one value never arrives the zero after it never arrives
    # either, and no later value can be read off. A match stated for this
    # convention says nothing about a rule with gaps.
    def printed(values):
        tape = []
        for value in values:
            if value is None:  # the search for this value runs forever
                return tape
            tape += [1] * value + [0]
        return tape

    def read(tape):
        values, run = [], 0
        for figure in tape:
            if figure:
                run += 1
            else:
                values.append(run)
                run = 0
        return values

    total = [3, 0, 2, 5, 1]
    if read(printed(total)) != total:
        fail("The output convention loses a value")
    for gap in range(len(total)):
        partial = total[:gap] + [None] + total[gap+1:]
        if read(printed(partial)) != total[:gap]:
            fail("A value after a gap was delivered")
    # A relation between input and output keeps the later values.
    graph = {(n, v) for n, v in enumerate([3, 0, None, 5, 1]) if v is not None}
    if {n for n, _ in graph} != {0, 1, 3, 4}:
        fail("The graph of a partial function")


def raw(link):
    match = re.fullmatch(r"https://github\.com/([^/]+/[^/]+)/blob/(.+)", link)
    return f"https://raw.githubusercontent.com/{match[1]}/{match[2]}" if match else link


def page_text(body, page):
    with tempfile.TemporaryDirectory() as room:
        name = Path(room) / "source.pdf"
        name.write_bytes(body)
        return check_output(["pdftotext", "-f", str(page), "-l", str(page), str(name), "-"]).decode()


def fetch(link):
    try:
        return check_output(["curl", "-sSfL", "--max-time", "120", link])
    except CalledProcessError as error:
        fail(f"Could not fetch {link}: curl exit {error.returncode}")


def online(data):
    """Fetch every source that was read and compare digest and fragments."""
    flat = lambda text: " ".join(text.split())
    for name, (link, digest, _) in SOURCES.items():
        if digest is None:
            continue
        item = data["sources"][name]
        body = fetch(raw(link))
        if sha256(body).hexdigest() != digest:
            fail(f"Fetched file differs for {name}")
        if not item["text_layer"]:
            continue  # page images: the digest is the whole check
        for key, entry in item["statements"].items():
            if "pdf_page" in entry:
                text = page_text(body, entry["pdf_page"])
            elif "line" in entry:
                text = body.decode().splitlines()[entry["line"] - 1]
            else:
                text = re.sub(r"<[^>]+>", " ", body.decode()).replace("&amp;", "&")
            if flat(entry["fragment"]) not in flat(text):
                fail(f"{key} was not found at {entry['where']}")


def main(argv=None):
    """Return 0 when every clause of the printed row is settled, 2 when the record holds and some are open."""
    parser = argparse.ArgumentParser()
    parser.add_argument("--online", action="store_true")
    args = parser.parse_args(argv)
    data = json.loads((HERE / "passages.json").read_text(encoding="utf-8"))
    validate(data)
    convention()
    label = check_ledger(data, (ROOT / LEDGER).read_text(encoding="utf-8"))
    check_book(data, (ROOT / BOOK).read_text(encoding="utf-8"))
    if args.online:
        online(data)
    waiting = open_clauses(data, label)
    print(f"Checked the passage record for L-3a against the {label} row. "
          f"Not settled by the sources: {', '.join(waiting) or 'none'}.")
    return 2 if waiting else 0


if __name__ == "__main__":
    raise SystemExit(main())
