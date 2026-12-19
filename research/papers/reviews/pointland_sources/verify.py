"""Review ledger row P27 and the remark after spec:pt-every against the texts they name.

Use --online to fetch the texts again. Exit status 0: every clause printed is settled by a text
that was read. 2: the record holds and clauses remain open. With --remark the status covers the
remark after spec:pt-every alone, the second obligation.
"""
import argparse
from hashlib import sha256
import html
import json
from pathlib import Path
import re
from subprocess import CalledProcessError, check_output
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
READ_ON = "2026-12-17"
OBLIGATIONS = ["L-P27", "X:thiele_machine_math_spec:remark-after-spec:pt-every"]
LEDGER = "monograph/checks/proof_map.md"
BOOK = "monograph/monograph.tex"
SPEC = "monograph/thiele_machine_math_spec.tex"
SUPPORTED, QUALIFIED = "supported", "supported with qualification"
UNSUPPORTED, UNVERIFIED = "not supported as written", "not verified"
VERDICTS = (SUPPORTED, QUALIFIED, UNSUPPORTED, UNVERIFIED)
OPEN = (UNSUPPORTED, UNVERIFIED)
LIMIT = 110  # longest fragment kept from any source
IMAGES = {"varela", "scott", "landauer"}  # read as page images; the digest is the whole online check

# Per source: link, SHA-256 of the file read, and for each statement relied
# on its location and a few identifying words.
SOURCES = {
    "euclid": (
        "https://github.com/PerseusDL/canonical-greekLit/blob/a0ba24d352ce6fdd1c356ae1e6fdce3bf31221d0/data/t"
        "lg1799/tlg001/tlg1799.tlg001.perseus-eng2.xml",
        "78e9fabcb038807c66e744e9abf12e4d74485289cdaa6dcfc12152ad32136029", {
            "E.def1": ("Book I, Definition 1, line 121", "A <term>point</term> is that which has no"),
        }),
    "abbott": (
        "https://github.com/GITenberg/Flatland--A-Romance-of-Many-Dimensions--Illustrated-_201/blob/37e64e10e"
        "da139f087c447de0fbae8eae0529889/201.txt",
        "276602781c1eb4f7ae9faa25eef38aa777796c0f2c70686bf54ac39e7f2c667c", {
            "A.section": ("section 20, heading, line 3488", "Section 20.  How the Sphere encouraged me in"),
            "A.distance": ("section 20, line 3524", "our ears till we checked our flight at a"),
            "A.realm": ("section 20, line 3531", "realm of Pointland, the Abyss of No"),
            "A.world": ("section 20, line 3534", "but confined to the non-dimensional Gulf.  He"),
            "A.own": ("section 20, line 3584", "as the Monarch understands them at all, he"),
        }),
    "hegel": (
        "https://github.com/theding0x/red-vault/blob/36edc65a13961bea55506a7e74c842cb15291196/reference/archi"
        "ve/hegel/works/hl/hlbeing.md",
        "5829b49a72c7cde09c705f25433a341cb936e261d12ab9ac8b720b5b74df9476", {
            "H.para": ("heading of paragraph 134, line 61", "§ 134"),
            "H.same": ("paragraph 134, line 63", "*Pure Being* and *pure nothing* are,"),
            "H.distinct": ("paragraph 134, line 63", "they are not the same, that they are"),
            "H.resolved": ("paragraph 134, line 63", "but by a difference which has equally"),
        }),
    "point_article": (
        "https://en.wikipedia.org/w/index.php?title=The_Point!&oldid=1390553296&action=raw",
        "05e65d8afd13f30b6faa8f01978e445185804c700809e21d625ce8c6f68e8dfe", {
            "WP.pointed": ("plot summary, line 44", "a \"pointed man\" pointing in all directions"),
            "WP.line": ("plot summary, line 44", "\"A point in every direction is the same as no"),
        }),
    "varela": (
        "http://homepages.math.uic.edu/~kauffman/VarelaCSR.pdf",
        "dec6ca7380232caac8767f464405ce88ca57886c173e6ef0efc774ed10fb61b8", {
            "V.third": ("p. 7, Two: The Calculus, item 2, Definition (Third State)",
                "Let there be a third state, distinguishable"),
            "V.auto": ("p. 7, item 2", "Let this state arise autonomously, that is,"),
            "V.order": ("p. 7, item 7, Initial 2", "Initial 2: Order"),
            "V.constancy": ("p. 7, item 7, Initial 3: a cross over the autonomous mark equals the autonomous mark",
                "Initial 3: Constancy"),
            "V.index": ("p. 23, Appendix, heading", "Index of Forms From the Calculus of"),
            "V.axiom2": ("p. 23, Appendix, Axioms", "2 The value of a crossing made again is not"),
            "V.t2": ("p. 23, Appendix, Theorems, T2", "If any space pervades an empty cross, the"),
        }),
    "scott": (
        "https://www.arabou.edu.kw/faculties/computer/Documents/ReadingList/ITC/a1976-scott.pdf",
        "c5f6a958bc27a1f914b96a7bc81f71492904d51e65a0e88614ff717d83ccfd4b", {
            "S.undefined": ("p. 638, left column", "where ⊥ is an extra element called \"the"),
            "S.order": ("p. 638, left column", "x ⊑ y iff either x = ⊥ or x = y,"),
            "S.info": ("p. 638, left column", "The element ⊥ has, therefore, empty"),
            "S.figure": ("p. 638, Figure 1: true and false side by side, ⊥ below both",
                "Fig. 1. The Boolean values."),
        }),
    "kripke": (
        "https://www.impan.pl/~kz/truthseminar/Kripke_Outline.pdf",
        "c63a44c5d0c3386679c5b01ecab9f6f6889b8e3e908188d92226ef785317939f", {
            "K.kleene": ("p. 700", "connectives is Kleene's strong three-valued"),
            "K.negation": ("p. 700", "is true (false) if P is false (true), and"),
            "K.note18": ("p. 700, footnote 18", "The valuation rules are those of S. C."),
            "K.defined": ("p. 703", "certain previously undefined truth values"),
            "K.retains": ("p. 704", "it retains its truth value at all higher"),
            "K.schemes": ("p. 712", "the schemes of Frege, Kleene, van Fraassen,"),
        }),
    "wheeler": (
        "https://jawarchive.files.wordpress.com/2012/03/informationquantumphysics.pdf",
        "1653d02c4dc309d837dbfa3ecdd7e9ccaadbb40d5fb151c9873217ccc0971af4", {
            "W.abstract": ("p. 309, abstract", "its ultimate significance from bits, binary"),
            "W.epitome": ("p. 309, abstract", "we epitomize in the phrase, it from bit."),
            "W.reprint": ("p. 309, footnote", "Reproduced from Proc. 3rd Int. Symp."),
            "W.hypothesis": ("p. 310", "taking for working hypothesis the most"),
            "W.answers": ("p. 310", "elicited answers to yes or no questions,"),
        }),
    "foerster": (
        "https://cepa.info/fulltexts/1270.pdf",
        "165abe5618e171606b84df2cd9310d879ce53e671b34cba4e3ed9e7c2a1318d2", {
            "F.tokens": ("p. 261", "tokens for stable behaviors"),
            "F.origin": ("p. 261, footnote", "This contribution was originally prepared for"),
            "F.repeat": ("p. 263, before equation 2", "Allow the operator COORD to operate on the"),
            "F.eigen": ("p. 264, before equation 8", "Should there exist values"),
        }),
    "kauffman": (
        "http://homepages.math.uic.edu/~kauffman/ReflexPublished.pdf",
        "e4e6bcd032209327962a65f5e24a71d3bd7693f67f1b9b9fba3fda0777616d74", {
            "KA.pioneered": ("p. 122, section 1", "as pioneered by Heinz von Foerster in his"),
            "KA.tokens": ("p. 122, section 1", "tokens for the behaviors of the organism,"),
            "KA.fixed": ("p. 122, section 2", "familiar objects of our experience are the"),
        }),
    "landauer": (
        "https://fab.cba.mit.edu/classes/862.22/notes/computation/Landauer-1961.pdf",
        "e05447da2e6e676b80cb0c7266a060c81c0c63d7f73f7ee611c37d5aaaa55775", {
            "L.force": ("p. 184, left column", "Can we then construct a single time-varying"),
            "L.either": ("p. 184, left column", "if it was initially in either the ONE state"),
            "L.none": ("p. 184, left column", "it is not possible to invent a single F(t)"),
            "L.lossy": ("p. 184, left column", "If, however, we permit the potential well to"),
            "L.closed": ("p. 187, right column", "The entropy of a closed system, e.g., a"),
            "L.elsewhere": ("p. 187, right column", "hence this entropy must appear elsewhere as a"),
        }),
    "bennett2003": (
        "https://arxiv.org/pdf/physics/0210005v2",
        "2bf1c386e945d3a9535678af25b55be91f5f52fb961ea0e81065e10ca2810eb5", {
            "B03.merge": ("p. 1, abstract", "a bit or the merging of two computation"),
            "B03.outside": ("p. 1, left column", "irreversible operation must be compensated by"),
            "B03.copy": ("p. 1, right column", "is allowed to save a copy of its input."),
        }),
    "bennett1973": (
        "https://mathweb.ucsd.edu/~sbuss/CourseWeb/Math268_2013W/Bennett_Reversibiity.pdf",
        "ad73fb54f0c0b97a3cddf0882598f84cc0e52cf16b7a851c214a854a38abce04", {
            "B73.whole": ("p. 525, Introduction", "(the partial function that maps each"),
            "B73.retrace": ("p. 525, abstract", "results by retracing the steps of the first"),
            "B73.tape": ("p. 525, Introduction", "given an extra tape (initially blank) on"),
            "B73.history": ("p. 526", "the history tape is not random"),
        }),
    "fredkin_toffoli": (
        "https://www.cs.princeton.edu/courses/archive/fall04/cos576/papers/fredkin_toffoli82.pdf",
        "5fbb497b30c0ea2c555dd2fc6d01a59664625ecf38f319ea5dd3d6f7af5cb757", {
            "FT.garbage": ("section 3, PDF page 8", "accept \"garbage\" from it alongside with the"),
            "FT.realization": ("section 3, PDF page 8", "This construction (Figure 5) is called a"),
            "FT.any": ("section 4, PDF page 11", "provided that an external supply of constants"),
            "FT.memo": ("reference list, PDF page 26", "Toffoli, T. (1980). \"Reversible computing,\""),
        }),
    "lecerf": (
        "https://revcomp.info/legacy/mpf/rc/Lecerf/english/english.html",
        "5d7643c0547f4348caeef184ed4e8738fa0ee9b1ecfa7b8e12dea0140eaec7d0", {
            "LC.simulate": ("section on simulation, Property a", "One can simulate an arbitrary Turing machine"),
            "LC.history": ("Property a, clause (4)", "represents the history of the computation of"),
            "LC.reverse": ("section Reversible Turing machines", "traversing in the opposite order the image"),
        }),
    "glitch": (
        "https://lamport.azurewebsites.net/pubs/glitch.pdf",
        "8e590b115b13212fe4c71d265fd79a00e5113768d8e90ee0dc0a97f32d14f4ca", {
            "G.principle": ("p. 1", "there will be inputs for which the device"),
            "G.pulses": ("p. 2", "A single positive voltage pulse will arrive"),
            "G.forever": ("p. 2", "the possibility of the device hanging up"),
        }),
    "buridan": (
        "https://lamport.azurewebsites.net/pubs/buridan.pdf",
        "fd878a56da9f9a4ed1d48da5c2028d25bb2d64d6fa0856006b9a93a8199e1cc2", {
            "LB.principle": ("p. 1", "having a continuous range of values cannot be"),
            "LB.arbiter": ("p. 9", "The Arbiter Problem is a classic example of"),
            "LB.unbounded": ("p. 12", "we cannot conclude from Buridan’s Principle"),
        }),
    "anderson": (
        "https://www.cs.unc.edu/~anderson/papers/acta91.pdf",
        "9c27c04d292cd9305ffd9c069f263d636420047b9ffb9d7746ffdaac3486a375", {
            "AG.discrete": ("title page, abstract", "We consider a discrete model for asynchronous"),
            "AG.feedback": ("p. 3", "that consist of only one gate and one wire"),
            "AG.initial": ("p. 4, Arbiter Construction Problem", "In the initial state, pin = qin = true"),
            "AG.bounded": ("p. 4, definition: delay-bounded when each initialized history is finite",
                "An arbiter is called delay-bounded"),
            "AG.exists": ("p. 4", "glitch-prone arbiters can be constructed"),
            "AG.theorem1": ("p. 5", "Theorem 1: There are glitch-prone arbiters."),
            "AG.valent": ("p. 6", "adapted from Fischer, Lynch, and Patterson [5]"),
            "AG.theorem2": ("p. 8", "Theorem 2: No arbiter circuit is"),
            "AG.without": ("p. 14, on removing the feedback restriction", "then a delay-bounded arbiter exists."),
        }),
    "heylighen": (
        "http://pespmc1.vub.ac.be/Papers/CausalityDist.pdf",
        "e9f9a5c47c9efcfea65ca77cb7a0fac39253c6cb6c41972f7e33984c0097594f", {
            "HY.abstract": ("p. 1, abstract", "is reformulated by defining causality as a"),
            "HY.principle": ("p. 3, principle (2)", "distinct causes have distinct effects (and vice-versa)"),
            "HY.bijective": ("p. 3, after (3)", "is (bijectively) mapped upon the distinction between"),
            "HY.spencer": ("p. 4, top", "Spencer-Brown's distinction algebra (1969)."),
            "HY.states": ("p. 4, on classical mechanics", "will remain distinct at all later times"),
            "HY.irreversible": ("p. 5, top", "distinct causes have equal (= non-distinct) effects"),
        }),
}
# Named in the row or the remark and not read. A clause that rests on one stays open.
UNREAD = {
    "film": "https://en.wikipedia.org/wiki/The_Point!",
    "spencer_brown": "https://archive.org/details/lawsofform0000spen",
    "kleene": "https://archive.org/details/introductiontome0000step",
    "toffoli1980": "https://dspace.mit.edu/handle/1721.1/148978",
}

# The match tables. Each part has a verdict. Joined in order the parts must
# reproduce the printed text, so an edited row or remark no longer matches.
_ROW = {"q0": SUPPORTED, "c1": QUALIFIED, "c2": QUALIFIED, "c3": QUALIFIED, "c4": UNVERIFIED,
        "q1": SUPPORTED, "c5": UNVERIFIED, "c6": SUPPORTED, "c7": SUPPORTED, "c8": UNVERIFIED, "c9": QUALIFIED,
        "q2": SUPPORTED, "c10": QUALIFIED, "c11": SUPPORTED, "c12": QUALIFIED,
        "q3": SUPPORTED, "c13": SUPPORTED, "c14": QUALIFIED, "c15": QUALIFIED, "c16": QUALIFIED,
        "q4": SUPPORTED, "c17": SUPPORTED, "c18": SUPPORTED, "c19": UNSUPPORTED, "k1": QUALIFIED}
ROWS = {
    "reviewed": ("4a66fab76c2aad7495411a9a040629f93e892a85319f6d039a616b82f71665a9", _ROW),
    "replacement": ("98de9fea96a63b1994178936e3c9288936294a886c5bf3dd9053aa4f308341a6", {**_ROW, "c19": SUPPORTED}),
}
# The same row as the book's ledger prints it.
LINES = {"reviewed": "7ef13eca6de640da0db723bbe0e5aa66adf116201d99e942f70e7975210689b7",
         "replacement": "468df18b4ae8f3d6f539ea45fe8028912ec8ced0f2e2a2965c5c98fc68e20c1a"}
REMARK = ("81eceda02382d0e81eef4e95f22a5964837b7df8b1d5f7d850f3d4cc7d4054ee",
          {"r1": QUALIFIED, "r2": QUALIFIED, "r3": QUALIFIED, "r4": QUALIFIED, "r5": QUALIFIED, "r6": QUALIFIED})
PASSAGES = {"B1": QUALIFIED, "B2": QUALIFIED, "B3": UNVERIFIED, "B4": SUPPORTED, "B5": QUALIFIED,
            "B6": SUPPORTED, "B7": UNVERIFIED, "B8": UNVERIFIED, "B9": SUPPORTED, "B10": SUPPORTED}
HEADINGS = ("q0", "q1", "q2", "q3", "q4")


def fail(message):
    raise ValueError(message)


def digest(text):
    return sha256(text.encode()).hexdigest()


def check_sources(data):
    sources = data["sources"]
    if set(sources) != SOURCES.keys() | UNREAD.keys():
        fail("Incomplete source inventory")
    for name, (link, file_digest, marks) in SOURCES.items():
        item = sources[name]
        if item["link"] != link or item["sha256"] != file_digest:
            fail(f"Source record differs for {name}")
        if not all(item[field] for field in ("citation", "version", "role", "read")):
            fail(f"Source record is incomplete for {name}")
        if item["text_layer"] is not (name not in IMAGES):
            fail(f"{name} misstates how it was read")
        if set(item["statements"]) != set(marks):
            fail(f"Statements differ for {name}")
        for key, (where, words) in marks.items():
            entry = item["statements"][key]
            if entry["where"] != where or words not in entry["fragment"] or len(entry["fragment"]) > LIMIT:
                fail(f"Passage {key} differs")
            if sum(field in entry for field in ("pdf_page", "line", "html")) != 1:
                fail(f"Passage {key} needs one location")
    for name, link in UNREAD.items():
        item = sources[name]
        if item["read"] is not False or item["link"] != link or item["statements"]:
            fail(f"{name} is recorded as unread")
        if not item["reason"] or not item["settles"] or "sha256" in item:
            fail(f"{name} needs what was tried and what would settle it")
    refused = data["refused"]
    if len(refused) < 5 or not all(entry["host"] and entry["status"] and entry["wanted"] for entry in refused):
        fail("The record of hosts that refused is incomplete")


def check_part(part, verdict, known):
    if part["verdict"] != verdict or verdict not in VERDICTS or not part["note"]:
        fail(f"Verdict for {part['id']} differs")
    cited, unread = part["statements"], part["unread"]
    if not set(cited) <= known or not set(unread) <= UNREAD.keys():
        fail(f"{part['id']} cites a passage outside the record")
    if part["id"] in HEADINGS:
        # The book's own question: it attributes nothing and cites nothing.
        if part.get("kind") != "heading" or cited or unread or verdict != SUPPORTED:
            fail(f"{part['id']} is a heading")
        return
    if part.get("kind", "clause") != "clause" or not (cited or unread):
        fail(f"{part['id']} cites nothing")
    # A sentence resting on a text that was not read can have no other verdict.
    if bool(unread) != (verdict == UNVERIFIED):
        fail(f"{part['id']} misstates what was read")


def row_text(row):
    return (row["prefix"] + " ".join(p["text"] for p in row["claim"]) + row["middle"]
            + " ".join(p["text"] for p in row["evidence"]) + row["suffix"])


def line_text(row):
    """The row as the book's ledger sets it: five groups of sentences."""
    groups = [" ".join(p["text"] for p in row["claim"] if p["group"] == g) for g in range(5)]
    return "P27.\\enspace " + "\\par\\smallskip ".join(groups) + " & cited & 0 \\\\"


def check_rows(data):
    known = {key for _, _, marks in SOURCES.values() for key in marks}
    if set(data["rows"]) != ROWS.keys() or set(data["ledger_line"]) != LINES.keys():
        fail("Both the reviewed row and its replacement are required")
    for label, (row_digest, verdicts) in ROWS.items():
        row = data["rows"][label]
        parts = row["claim"] + row["evidence"]
        if row_text(row) != row["text"] or digest(row["text"]) != row_digest or row["sha256"] != row_digest:
            fail(f"The {label} row no longer matches its parts")
        if [p["id"] for p in parts] != list(verdicts):
            fail(f"The {label} match table is incomplete")
        if [p["group"] for p in row["claim"]] != sorted(p["group"] for p in row["claim"]):
            fail(f"The {label} row has its groups out of order")
        for part in parts:
            check_part(part, verdicts[part["id"]], known)
        line = data["ledger_line"][label]
        if line_text(row) != line["text"] or digest(line["text"]) != LINES[label] or line["sha256"] != LINES[label]:
            fail(f"The {label} ledger line no longer matches the row")
    if UNSUPPORTED in ROWS["replacement"][1].values():
        fail("The replacement repeats an unsupported sentence")
    old, new = (data["rows"][label]["claim"] for label in ROWS)
    changed = [(a["text"], b["text"]) for a, b in zip(old, new) if a["text"] != b["text"]]
    wanted = [a["text"] for a in old if a["verdict"] == UNSUPPORTED]
    if [a for a, _ in changed] != wanted:
        fail("The replacement must change the unsupported sentences and no others")
    listed = {(entry["old"], entry["new"]) for entry in data["replacements"]}
    if listed != set(changed) or not all(entry["where"] for entry in data["replacements"]):
        fail("The list of replacements differs from the rows")


def check_remark(data):
    known = {key for _, _, marks in SOURCES.values() for key in marks}
    if set(data["remark"]) != {"reviewed", "replacement"}:
        fail("The remark record is incomplete")
    remark = data["remark"]["reviewed"]
    text = remark["prefix"] + "".join(p["text"] for p in remark["parts"]) + remark["suffix"]
    if text != remark["text"] or digest(text) != REMARK[0] or remark["sha256"] != REMARK[0]:
        fail("The remark no longer matches its parts")
    if [p["id"] for p in remark["parts"]] != list(REMARK[1]):
        fail("The remark's match table is incomplete")
    for part in remark["parts"]:
        check_part(part, REMARK[1][part["id"]], known)
    # A replacement is proposed exactly when a part says more than its source.
    if (data["remark"]["replacement"] is not None) != (UNSUPPORTED in REMARK[1].values()):
        fail("The remark needs a replacement exactly when a part is unsupported")


def check_passages(data):
    known = {key for _, _, marks in SOURCES.values() for key in marks}
    passages = {p["id"]: p for p in data["book"]}
    if list(passages) != list(PASSAGES):
        fail("Book passages differ")
    for key, verdict in PASSAGES.items():
        entry = passages[key]
        if entry["verdict"] != verdict or not entry["note"] or not entry["where"] or not entry["text"]:
            fail(f"Book passage {key} differs")
        if not set(entry["statements"]) <= known or not set(entry["unread"]) <= UNREAD.keys():
            fail(f"Book passage {key} cites a passage outside the record")
        if not (entry["statements"] or entry["unread"]) or bool(entry["unread"]) != (verdict == UNVERIFIED):
            fail(f"Book passage {key} misstates what was read")
        if (verdict == UNSUPPORTED) != ("replacement" in entry):
            fail(f"Book passage {key} needs exactly one replacement when unsupported")
        if "suggested" in entry and (verdict != QUALIFIED or entry["suggested"] == entry["text"]):
            fail(f"Book passage {key} carries a suggestion it does not need")


def validate(data):
    if data["obligations"] != OBLIGATIONS or data["read_on"] != READ_ON:
        fail("Wrong obligations or date")
    if (data["ledger"], data["book_file"], data["spec"]) != (LEDGER, BOOK, SPEC):
        fail("Wrong files")
    check_sources(data)
    check_rows(data)
    check_remark(data)
    check_passages(data)


def open_clauses(data, label):
    """The clauses of the given form of the row that no text read settles."""
    row = data["rows"][label]
    return [p["id"] for p in row["claim"] + row["evidence"] if p["verdict"] in OPEN]


def open_parts(data):
    return [p["id"] for p in data["remark"]["reviewed"]["parts"] if p["verdict"] in OPEN]


def printed(found, forms, name):
    if len(found) != 1:
        fail(f"{name} is missing or repeated")
    for label, form in forms.items():
        if form is not None and form["text"] == found[0]:
            return label
    fail(f"{name} changed: read it against the sources again")


def check_ledger(data, ledger):
    """Return which recorded row the proof map now prints."""
    return printed([line for line in ledger.splitlines() if line.startswith("| P27 |")], data["rows"], "Row P27")


def check_line(data, book):
    """Return which recorded form of the row the book's ledger now prints."""
    found = [line for line in book.splitlines() if line.startswith("P27.\\enspace")]
    return printed(found, data["ledger_line"], "Ledger line P27")


def check_spec(data, spec):
    """Return which recorded form of the remark follows spec:pt-every."""
    label = spec.find("\\label{spec:pt-every}")
    start = spec.find("\\begin{remark}", label) if label >= 0 else -1
    end = spec.find("\\end{remark}", start) if start >= 0 else -1
    found = [spec[start:end + len("\\end{remark}")]] if end >= 0 else []
    if spec.count("\\label{spec:pt-every}") != 1:
        found = []
    return printed(found, data["remark"], "The remark after spec:pt-every")


def check_book(data, book):
    """Each recorded book sentence must be printed in a form this review read."""
    for entry in data["book"]:
        forms = [entry[field] for field in ("text", "replacement", "suggested") if field in entry]
        if sum(book.count(form) for form in forms) != 1:
            fail(f"Book passage {entry['id']} changed: read it against the sources again")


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
        return check_output(["curl", "-sSfL", "--max-time", "180", raw(link)])
    except CalledProcessError as error:
        fail(f"Could not fetch {link}: curl exit {error.returncode}")


def online(data):
    """Fetch every source that was read and compare digest and fragments."""
    flat = lambda text: " ".join(text.split())
    for name, (link, file_digest, _) in SOURCES.items():
        item = data["sources"][name]
        body = fetch(link)
        if sha256(body).hexdigest() != file_digest:
            fail(f"Fetched file differs for {name}")
        if not item["text_layer"]:
            continue  # page images: the digest is the whole check
        for key, entry in item["statements"].items():
            if "pdf_page" in entry:
                text = page_text(body, entry["pdf_page"])
            elif "line" in entry:
                text = body.decode().splitlines()[entry["line"] - 1]
            else:
                text = html.unescape(re.sub(r"<[^>]+>", " ", body.decode(errors="replace")))
            if flat(entry["fragment"]) not in flat(text):
                fail(f"{key} was not found at {entry['where']}")


def main(argv=None):
    """Return 0 when every printed clause is settled, 2 when the record holds and some are open."""
    parser = argparse.ArgumentParser()
    parser.add_argument("--online", action="store_true")
    parser.add_argument("--remark", action="store_true", help="report on the remark alone")
    args = parser.parse_args(argv)
    data = json.loads((HERE / "passages.json").read_text(encoding="utf-8"))
    validate(data)
    book = (ROOT / BOOK).read_text(encoding="utf-8")
    row = check_ledger(data, (ROOT / LEDGER).read_text(encoding="utf-8"))
    line = check_line(data, book)
    remark = check_spec(data, (ROOT / SPEC).read_text(encoding="utf-8"))
    check_book(data, book)
    if args.online:
        online(data)
    waiting = sorted(set(open_clauses(data, row)) | set(open_clauses(data, line)),
                     key=list(ROWS["reviewed"][1]).index)
    parts = open_parts(data)
    print(f"Checked the passage record for L-P27 against the {row} row and the {line} ledger line, "
          f"and for pt-every against the {remark} remark.")
    print(f"Row P27, not settled by the sources: {', '.join(waiting) or 'none'}.")
    print(f"Remark, not settled by the sources: {', '.join(parts) or 'none'}.")
    if args.remark:
        return 2 if parts else 0
    return 2 if waiting or parts else 0


if __name__ == "__main__":
    raise SystemExit(main())
