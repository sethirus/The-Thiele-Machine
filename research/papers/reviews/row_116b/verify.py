"""Review ledger row 116b against the texts it names. Use --online to fetch them again.

Exit status 0: every clause of the printed row and every book sentence is settled.
2: the record holds and clauses remain open.
"""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
from math import log
from pathlib import Path
import re
from subprocess import CalledProcessError, check_output
import tempfile
import unicodedata

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
READ_ON = "2026-12-17"
LEDGER = "monograph/checks/proof_map.md"
BOOK = "monograph/monograph.tex"
WIPING = "monograph/checks/ch23_wiping.v"
ONE_BATH = "research/frame/one_bath.md"
S, Q, N, U = "supported", "supported with qualification", "not supported as written", "not verified"
VERDICTS = (S, Q, N, U)
OPEN = (N, U)
LIMIT = 110  # longest fragment kept from any source

ARX = "https://arxiv.org/pdf/"
MIT = "https://fab.cba.mit.edu/classes/862.22/notes/computation/"
KY = "https://github.com/kylehg/church-turing/blob/0cbb0a49636612ad8efd71d41677ef19fb9b2cf1/reading/"

# Per source: stable link, SHA-256 of the fetched file, and for each
# statement relied on its location and a few identifying words.
SOURCES = {
    "turing1936": (KY + "on-computable-numbers-with-an-application-to-the-entscheidungsproblem.pdf",
                   "a126650c315e998ba96ea8248a60bde0afe60fec3e810acfc2b6c70d3b0e9f36", {
        "T.erase": ("p. 231, section 1", "erases the scanned symbol"),
        "T.notes": ("p. 232, section 1", "rough notes which will be liable to erasure"),
        "T.E": ("p. 233, section 3", "the scanned symbol is erased"),
        "T.alternate": ("p. 234, section 3", "alternate squares"),
        "T.place": ("p. 234, section 3", "erased when we have finished with them"),
        "T.ink": ("p. 249, footnote", "printer's ink")}),
    "bennett1982": (MIT + "Bennett-1982.pdf",
                    "265b3bb546fb083d698ea95fa3ff13c41ac378285160fcd62abbf6d86b696b50", {
        "B.law": ("p. 906, abstract", "breaking the second law"),
        "B.room": ("p. 906, abstract", "to make room for the next"),
        "B.abstract": ("p. 906, abstract", "has fuel value"),
        "B.turing": ("p. 909, Figure 1 caption", "Turing machines, like other computers, often throw away information"),
        "B.avoid": ("p. 922, section 4", "such as erasure"),
        "B.many": ("p. 927, section 5", "many-to-one mapping"),
        "B.next": ("p. 927, section 5", "in preparation for the next measurement"),
        "B.cycle": ("p. 928, section 5", "cycle of operation"),
        "B.erase": ("p. 929, section 5", "must be erased to put the demon back"),
        "B.heat": ("p. 929, section 5", "converted into heat again"),
        "B.low": ("p. 934, section 5", "low entropy"),
        "B.fuel": ("p. 935, section 5", "N zeros would similarly serve as a fuel"),
        "B.work": ("p. 935, section 5", "useful work as it randomized itself"),
        "B.quote": ("p. 935, section 5", "equal to the fuel value of the blank tape it produced")}),
    "wolf2018": (ARX + "1810.05276v1", "8bb9ab201b0fe0ad281b6548c45898e6c28377c82efd592a41b345031098466f", {
        "W.resource": ("p. 5", "0-string is the demon’s resource"),
        "W.value": ("p. 5, continued on p. 6", "all-0-string has work"),
        "W.extract": ("p. 6", "extract kT N ln 2 free energy"),
        "W.finite": ("p. 6", "assumed to be finite — there would be infinite “work value”"),
        "W.kelvin": ("p. 10, section 4", "A single heat bath alone has no work value"),
        "W.count": ("p. 10, section 4", "no reversible circuit that concentrates")}),
    "coiteux2022": (ARX + "2206.01501v1", "498956aa1e97f8b7232757325ead01e61cf7e6209f866956acf0ec2af99a7b1a", {
        "C.converse": ("p. 7, section 2.2", "randomizing n blank bits"),
        "C.proxy": ("p. 7, section 2.2", "proxy for free-energy"),
        "C.reversible": ("p. 8, Definition 1", "reversible, deterministic, universal"),
        "C.tape": ("p. 8, Definition 1", "initially blank free-energy tape"),
        "C.meter": ("p. 8, Definition 2", "the last cell with a 1"),
        "C.consume": ("p. 9", "consumes an amount"),
        "C.pow": ("p. 9, Definition 3", "proof-of-work of value"),
        "C.count": ("p. 12, before Lemma 1", "maximum number of erased bits")}),
    "wolpert_v3": (ARX + "1905.05669v3", "d767b1ed02eb05e8be64864e4b4ac46aa244f951cdcbc4787111253008d6e75f", {
        "P.cycle": ("p. 44, section VII", "memory gets reinitialized after each iteration"),
        "P.cyclic": ("p. 44, section VII", "cyclic device"),
        "P.analog": ("p. 71, section XI", "exactly analogous to the supposed thermodynamic benefits of running a Maxwell’s demon"),
        "P.single": ("p. 71, section XI", "in just a single run of your system"),
        "P.vapor": ("p. 71, section XI", "to complete a full cycle, the miracle vaporizes")}),
    "wolpert_v1": (ARX + "1905.05669v1", "65349b006fe71c5c883164da323b985ac84865491cf4ae3120723267fb4699d2", {
        "P1.cycle": ("p. 44, section VII", "memory gets reinitialized after each iteration"),
        "P1.run": ("p. 44, section VII", "reinitialized by the end of each run"),
        "P1.other": ("p. 71, section XI", "As it turns out, there are some thermodynamic advantages")}),
    "wolpert_v2": (ARX + "1905.05669v2", "4754187de84404c290208afd4d72de7c8623ebc9ab2f251af292444452a1cd47", {
        "P2.cycle": ("p. 44, section VII", "memory gets reinitialized after each iteration"),
        "P2.run": ("p. 44, section VII", "reinitialized by the end of each run"),
        "P2.other": ("p. 71, section XI", "As it turns out, there are some thermodynamic advantages")}),
    "bub2001": (ARX + "quant-ph/0203017v1", "1569fa8ec7ade8ccc8abaa86b687eff52554c75fa13a381869baeaa096292255", {
        "U.objective": ("p. 2, quoting Szilard", "perpetual-motion machine of the second kind"),
        "U.computer": ("p. 2", "demon incorporating a computer"),
        "U.szilard": ("p. 3", "k log 2 per bit of information, was first proposed by Szilard"),
        "U.brillouin": ("p. 3", "elaborated by Brillouin"),
        "U.engine": ("p. 8, section 4", "1-molecule engine"),
        "U.reset": ("p. 9, section 4", "resetting the memory to 0")}),
    "szilard1964": (MIT + "Szilard-1929.pdf", "505853f00a1c458ef90105b6f18278917d968d5720895b2c9f3ae477871dee34", {
        "S.objective": ("p. 301, opening", "of the second kind, if one permits an"),
        "S.define": ("p. 302", "lift a weight at the expense of"),
        "S.bath": ("p. 303", "heat reservoir of a given temperature"),
        "S.engine": ("p. 303", "single molecule"),
        "S.repeat": ("p. 303", "repeated as many times as desired")}),
    # Files of this repository, read in place: no link to fetch and no digest.
    "repository": (WIPING + " and " + ONE_BATH, None, {
        "K.merge": (WIPING, "a_wipe_lands_two_on_one"),
        "K.rounds": (WIPING, "a_wipe_clears_every_round"),
        "K.room": (WIPING, "n_bits_take_n_blank_bits"),
        "K.swap": (WIPING, "a_swap_clears_it"),
        "O.value": (ONE_BATH, "does not specify a heat or work value"),
        "O.budget": (ONE_BATH, "I_initial(A;R) − I_final(A;R)"),
        "O.supply": (ONE_BATH, "as if it were the original supply")}),
}
# Words searched for in the whole text of a source and found nowhere.
ABSENT = {"turing1936": ["charge", "price", "energy"], "bennett1982": ["perpetu"], "wolf2018": ["perpetu"],
          "coiteux2022": ["perpetu"], "wolpert_v3": ["perpetu"],
          "wolpert_v1": ["miracle", "exactly analogous"], "wolpert_v2": ["miracle", "exactly analogous"]}
# Published versions that were not read, and the text read in their place.
UNREAD = {
    "wolpert_jpa": ("https://doi.org/10.1088/1751-8121/ab0850", "wolpert_v1"),
    "wolf_lncs": ("https://link.springer.com/book/10.1007/978-3-319-98355-4", "wolf2018"),
    "bub_shpmp": ("https://doi.org/10.1016/S1355-2198(01)00023-5", "bub2001"),
    "szilard1929": ("https://doi.org/10.1007/BF01341281", "szilard1964"),
}

# The match table. Each part of the row has a verdict. Joined in order the
# parts must reproduce the row, so an edited row no longer matches.
CLAIM = {"s1": Q, "s2": S, "s3": Q, "s4": S, "s5": Q, "s6": Q, "s7": Q}
ROWS = {
    "reviewed": ("b26bfab35bdc05b53877d85fab1dcfacd8ccf0315360821d1825df03276fb3ae", {**CLAIM, "e1": N, "e2": S}),
    "replacement": ("74890a2b56c3324059e0a92731cc98d2e9db256264168479447dd11ed633d87e", {**CLAIM, "r1": Q, "e2": S}),
}
PASSAGES = {"B1": S, "B2": S, "B3": Q, "B4": S, "B5": Q, "B6": Q, "B7": Q, "B8": S, "B9": S, "B10": Q,
            "B11": Q, "B12": Q, "B13": S, "B14": Q, "B15": S, "B16": N, "B17": S, "B18": S, "B19": Q,
            "B20": S, "B21": Q, "B22": Q, "B23": S, "B24": Q, "B25": Q, "B26": Q, "B27": N, "B28": S}
# What the single-bath proof assumes, and whether the row says it.
HYPOTHESES = {"h1": "partly stated", "h2": "left out", "h3": "partly stated", "h4": "left out", "h5": "left out",
              "h6": "stated", "h7": "partly stated", "h8": "partly stated", "h9": "left out", "h10": "left out",
              "h11": "stated"}
# The comparison may be printed only beside one of these marks of authorship.
MARKS = ("Here is the comparison I draw with physics.", "the reading is mine",
         "My picture for that comes from a heat engine.", "In my tape picture")


def fail(message):
    raise ValueError(message)


def flat(text):
    return " ".join(unicodedata.normalize("NFC", text).split())


def check_sources(data):
    sources = data["sources"]
    if set(sources) != SOURCES.keys():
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
            if digest is not None and not isinstance(entry.get("pdf_page"), int):
                fail(f"Passage {key} has no page to refetch")
        if item.get("absent", []) != ABSENT.get(name, []):
            fail(f"The searches recorded for {name} differ")
    if set(data["unread_versions"]) != UNREAD.keys():
        fail("The list of unread versions differs")
    for name, (link, stand_in) in UNREAD.items():
        item = data["unread_versions"][name]
        if item["link"] != link or item["stands_in"] != stand_in or not item["reason"]:
            fail(f"{name} is recorded as unread")
    for item in data["refused"]:
        if not item["link"] or not item["result"]:
            fail("A refused request lacks its link or its result")
    if len(data["refused"]) < 9:
        fail("The list of refused requests is shorter than the one recorded")


def check_part(part, verdict, known):
    if part["verdict"] != verdict or verdict not in VERDICTS or not part["note"]:
        fail(f"Verdict for {part['id']} differs")
    if not set(part["statements"]) <= known:
        fail(f"{part['id']} cites a passage outside the record")
    # A clause whose source was not obtained cites nothing and says what was tried.
    # Every other clause cites at least one passage that was read.
    if (verdict == U) != (not part["statements"]) or (verdict == U) != bool(part.get("tried")):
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
    if set(ROWS["replacement"][1].values()) & set(OPEN):
        fail("The replacement repeats an unsupported sentence")
    passages = {p["id"]: p for p in data["book"]}
    if set(passages) != PASSAGES.keys() or len(passages) != len(data["book"]):
        fail("Book passages differ")
    for key, verdict in PASSAGES.items():
        entry = passages[key]
        if not entry["text"] or not entry["where"]:
            fail(f"Book passage {key} differs")
        check_part(entry, verdict, known)
        if (verdict == N) != ("replacement" in entry):
            fail(f"Book passage {key} needs exactly one replacement when unsupported")
        if "replacement" in entry and (not entry["replacement"] or entry["text"] in entry["replacement"]):
            fail(f"The replacement for {key} repeats the reviewed sentence")


def check_reading(data):
    reading = data["reading"]
    items = {h["id"]: h for h in reading["hypotheses"]}
    if set(items) != HYPOTHESES.keys() or len(items) != len(reading["hypotheses"]):
        fail("The list of hypotheses differs")
    for key, status in HYPOTHESES.items():
        item = items[key]
        if item["status"] != status or not item["note"] or not item["comment"]:
            fail(f"Hypothesis {key} differs")
        # A hypothesis is left out exactly when no words of the row are offered for it.
        if (status == "left out") != (item["row"] is None):
            fail(f"Hypothesis {key} misstates what the row says")
        for row in data["rows"].values():
            if item["row"] is not None and item["row"] not in row["text"]:
                fail(f"Hypothesis {key} quotes words the row does not print")
    if tuple(m["marker"] for m in reading["marks"]) != MARKS or reading["phrase"] != "perpetual motion":
        fail("The marks of authorship differ")
    if reading["printed"] != 2 or not reading["where_the_sources_stop"]:
        fail("The record of where the comparison is printed differs")
    for row in data["rows"].values():
        claim = " ".join(p["text"] for p in row["claim"])
        evidence = " ".join(p["text"] for p in row["evidence"])
        if reading["phrase"] not in claim or MARKS[0] not in claim or MARKS[1] not in evidence:
            fail("A recorded row prints the comparison without marking it as the author's")
        if claim.index(MARKS[0]) > claim.index(reading["phrase"]):
            fail("The mark of authorship must come before the comparison")


def one_bath_example():
    """Replay the three-bit example of the single-bath note with exact fractions.

    Engine bit A, receiver R and bath B. Energies in units of kT: zero for the
    engine, 0 and ln 2 for the receiver and for the bath. The engine's own
    distribution comes back and the receiver still gains on average, because
    engine and receiver started correlated. So "completely back as it was"
    has to mean the joint state, with the correlation counted as a supply.
    """
    ln2, third = log(2), Fraction(1, 3)
    start = {}
    for (a, r), weight in {(0, 0): Fraction(3, 5), (1, 1): Fraction(2, 5)}.items():
        for b, chance in ((0, 1 - third), (1, third)):  # Gibbs: the level ln 2 has half the weight of 0
            start[a, r, b] = weight * chance
    gate = lambda a, r, b: (a, b, r) if a == 0 else (a, r, b)  # swap R and B when A is zero
    if any(gate(*gate(*state)) != state or sum(gate(*state)[1:]) != sum(state[1:]) for state in start):
        fail("The gate is not an energy-preserving involution")
    final = {}
    for state, weight in start.items():
        final[gate(*state)] = final.get(gate(*state), 0) + weight

    def marginal(dist, *places):
        out = {}
        for state, weight in dist.items():
            key = tuple(state[i] for i in places)
            out[key] = out.get(key, 0) + weight
        return out

    entropy = lambda dist: -sum(float(w) * log(w) for w in dist.values() if w)
    shared = lambda dist: entropy(marginal(dist, 0)) + entropy(marginal(dist, 1)) - entropy(marginal(dist, 0, 1))
    if marginal(start, 0) != marginal(final, 0):
        fail("The engine's own distribution did not come back")
    up = lambda dist, place: marginal(dist, place).get((1,), 0)
    gain = up(final, 1) - up(start, 1)  # in units of ln 2
    if gain != Fraction(1, 5) or up(start, 2) - up(final, 2) != gain:
        fail("The receiver's mean gain is not (ln 2)/5 taken from the bath")
    if abs(entropy(marginal(final, 1)) - entropy(marginal(start, 1))) > 1e-12:
        fail("The receiver's entropy changed")
    if sum(w for (a, r, _), w in final.items() if a != r) != Fraction(1, 5):
        fail("Engine and receiver should now disagree one time in five")
    # The budget of the note: gain <= change of receiver entropy + shared information spent.
    budget = shared(start) - shared(final)
    if not 0 < float(gain) * ln2 <= budget:
        fail("The gain exceeds the correlation spent")
    # With an independent start of the same two distributions nothing is gained on average.
    if shared({(a, r): pa * pr for (a,), pa in marginal(start, 0).items()
               for (r,), pr in marginal(start, 1).items()}) > 1e-12:
        fail("An independent start shares information")
    return float(gain) * ln2, budget


def validate(data):
    if data["obligation"] != "L-116b" or data["read_on"] != READ_ON or data["ledger"] != LEDGER:
        fail("Wrong obligation, date or ledger")
    check_sources(data)
    check_rows(data)
    check_reading(data)
    return one_bath_example()


def open_clauses(data, label):
    row = data["rows"][label]
    return [p["id"] for p in row["claim"] + row["evidence"] if p["verdict"] in OPEN]


def check_ledger(data, ledger):
    """Return which recorded row the ledger now prints."""
    found = [line for line in ledger.splitlines() if line.startswith("| 116b |")]
    if len(found) != 1:
        fail("Row 116b is missing or repeated")
    for label, row in data["rows"].items():
        if row["text"] == found[0]:
            return label
    fail("Row 116b changed: read it against the sources again")


def check_book(data, book):
    """Return the passages the book still prints in a form the sources do not settle."""
    waiting = []
    for entry in data["book"]:
        if entry["text"] in book:
            if entry["verdict"] in OPEN:
                waiting.append(entry["id"])
        elif "replacement" not in entry or entry["replacement"] not in book:
            fail(f"Book passage {entry['id']} changed: read it against the sources again")
    # Wherever the comparison is printed it must sit beside a mark that it is the author's.
    reading = data["reading"]
    printed = [line for line in book.splitlines() if reading["phrase"] in line]
    if len(printed) != reading["printed"]:
        fail("The comparison is printed in a place this review did not read")
    for line in printed:
        if not any(mark in line for mark in MARKS):
            fail("The comparison is printed without a mark that it is the author's")
    return waiting


def check_repository(data, read):
    """The wiping proof and the single-bath note must still say what the review read in them."""
    for key, entry in data["sources"]["repository"]["statements"].items():
        if flat(entry["fragment"]) not in flat(read(entry["where"])):
            fail(f"{key} is no longer in {entry['where']}")
    note = flat(read(ONE_BATH))
    for item in data["reading"]["hypotheses"]:
        if flat(item["note"]) not in note:
            fail(f"Hypothesis {item['id']} is no longer in the single-bath note")


def raw(link):
    match = re.fullmatch(r"https://github\.com/([^/]+/[^/]+)/blob/(.+)", link)
    return f"https://raw.githubusercontent.com/{match[1]}/{match[2]}" if match else link


def pdf_text(body, page=None):
    with tempfile.TemporaryDirectory() as room:
        name = Path(room) / "source.pdf"
        name.write_bytes(body)
        pages = ["-f", str(page), "-l", str(page)] if page else []
        return check_output(["pdftotext", "-q", *pages, str(name), "-"]).decode("utf-8", "replace")


def fetch(link):
    try:
        return check_output(["curl", "-sSfL", "--max-time", "120", link])
    except CalledProcessError as error:
        fail(f"Could not fetch {link}: curl exit {error.returncode}")


def online(data):
    """Fetch every source that was read and compare digest, fragments and the recorded searches."""
    for name, (link, digest, _) in SOURCES.items():
        if digest is None:
            continue
        item = data["sources"][name]
        body = fetch(raw(link))
        if sha256(body).hexdigest() != digest:
            fail(f"Fetched file differs for {name}")
        for key, entry in item["statements"].items():
            if flat(entry["fragment"]) not in flat(pdf_text(body, entry["pdf_page"])):
                fail(f"{key} was not found at {entry['where']}")
        whole = flat(pdf_text(body)) if item.get("absent") else ""
        for words in item.get("absent", []):
            if words in whole:
                fail(f"{name} holds the words '{words}', which the review recorded as absent")


def read(name):
    return (ROOT / name).read_text(encoding="utf-8")


def main(argv=None):
    """Return 0 when row and book are settled, 2 when the record holds and clauses remain open."""
    parser = argparse.ArgumentParser()
    parser.add_argument("--online", action="store_true")
    args = parser.parse_args(argv)
    data = json.loads((HERE / "passages.json").read_text(encoding="utf-8"))
    validate(data)
    check_repository(data, read)
    label = check_ledger(data, read(LEDGER))
    waiting = check_book(data, read(BOOK))
    if args.online:
        online(data)
    row = open_clauses(data, label)
    print(f"Checked the passage record for L-116b against the {label} row.")
    print("Row clauses not settled by the sources:", ", ".join(row) or "none")
    print("Book sentences not settled by the sources:", ", ".join(waiting) or "none")
    return 2 if row or waiting else 0


if __name__ == "__main__":
    raise SystemExit(main())
