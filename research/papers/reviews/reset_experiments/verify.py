"""Review ledger row 73g against the laboratory reports it names. Use --online to fetch them again.

Exit status 0: row and book agree with the sources. 2: the record holds and sentences remain open.
"""
import argparse
from hashlib import sha256
import json
from math import hypot, log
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
VERDICTS = ("supported", "supported with qualification", "not supported as written")
LIMIT = 120  # longest fragment kept from any source
ARX = "https://arxiv.org/pdf/"

# Per source: stable link, SHA-256 of the fetched file, and for each
# statement relied on its location and a few identifying words.
SOURCES = {
    "jun2014": (ARX + "1408.5089v1", "97e9f107a68554016bafc14700bb879e7f8b1bd8b966741225bc85cece530eb6", {
        "J.abstract": ("p. 1, abstract", "work of at least kT ln 2"),
        "J.virtual": ("p. 2", "based on the measured position"),
        "J.particle": ("p. 2", "200-nm fluorescent particles"),
        "J.notilt": ("p. 3", "there is no tilt"),
        "J.work": ("p. 3, before equation 2", "Sekimoto"),
        "J.pointerr": ("p. 3", "±0.10 kT"),
        "J.table": ("p. 4, Table I", "full erasure (p = 1) 0.71"),
        "J.caption": ("p. 4, Table I caption", "compatible with ln 2"),
        "J.fit": ("p. 4, before equation 3", "infinite cycle times")}),
    "gavrilov2016": (ARX + "1607.02458v2", "c542249f9a2c8e57f698779bcab39adef73002dbea19ff39741a0ad2663bdd22", {
        "G.abstract": ("p. 1, abstract", "can be less than kT ln 2"),
        "G.bead": ("p. 1", "silica bead"),
        "G.eta": ("p. 2", "right-hand well is larger"),
        "G.sym": ("p. 2, Result", "0.72±0.08"),
        "G.large": ("p. 2, Result", "larger well is 0.25 ± 0.07"),
        "G.small": ("p. 2, Result", "above the limit when erasing to the smaller well"),
        "G.bound": ("p. 3, before equation 1", "bounded from below"),
        "G.irrev": ("p. 4, Figure 4 caption", "requires more work")}),
    "dago2026": (ARX + "2602.06560v2", "c6707fdadbe755a4cc37354e1b26729c6b82f83d42f78ff3b4ddb5eb2fc67a5d", {
        "D.units": ("p. 2", "kB T0 as the unit energy"),
        "D.switch": ("p. 2", "changing the sign of x1"),
        "D.well": ("p. 2", "two distinct"),
        "D.hyst": ("p. 2", "comparator with hysteresis"),
        "D.text": ("p. 3", "0.54 = 0.78 L0"),
        "D.neg": ("p. 3", "exceeded by 30%"),
        "D.heat": ("p. 3", "independent measurement of the work and heat"),
        "D.reset": ("p. 3, Figure 2 caption", "end in logical state 0"),
        "D.work": ("p. 3, Figure 2 caption", "0.53 ± 0.005"),
        "D.negcap": ("p. 3, Figure 2 caption", "120% of the Landauer bound"),
        "D.avg": ("p. 4", "weighted average of the kinetic temperature"),
        "D.leff": ("p. 4, equation 7", "Leff = 0.54 = 0.78 L0"),
        "D.teff": ("p. 5", "Teff = 0.78 T0"),
        "D.demon": ("p. 5, Conclusion", "Maxwell demon effectively embedded in the feedback loop"),
        "D.remember": ("p. 5, Conclusion", "which well the system occupied previously")}),
    "berut2015": (ARX + "1503.06537v1", "9554140c18a64048313597b7e22005bf76c18022e9735995f5b23f984daa75fb", {
        "B.lyon": ("p. 1", "Ecole Normale"),
        "B.prev": ("p. 4", "two previous articles"),
        "B.ref": ("p. 25, reference 3", "Eric Lutz"),
        "B.gen": ("p. 3, before equation 1", "bound is generalised"),
        "B.bead": ("p. 4", "silica beads (radius R = 1.00 ± 0.05"),
        "B.high": ("p. 7", "about 3000 s"),
        "B.low": ("p. 7", "∼ 10 s"),
        "B.total": ("p. 7", "Tlow +τ +Thigh"),
        "B.drag": ("p. 10, before equation 13", "heat dissipated by the external drag force"),
        "B.cond": ("p. 12", "trajectories where the memory is erased"),
        "B.err": ("p. 13, Figure 8 caption", "±0.15 kB T"),
        "B.fit": ("p. 13", "B = 8.15 kB T s"),
        "B.const": ("p. 14", "A = 0.72 kB T"),
        "B.below": ("p. 14", "dissipate less heat than the Landauer"),
        "B.cond0": ("p. 17, equation 25", "ln(2) + ln(PS force )"),
        "B.all": ("p. 17, after equation 27", "PS force < 100 %")}),
    "berut2013": (ARX + "1302.4417v3", "5ebde7b107dd321b540e51718c89965f22be78302c225c723d40d2321ffdce93", {
        "E.bound": ("p. 4, equation 9", "ln(2) + ln(PS )"),
        "E.vj": ("p. 4", "Vaikuntanathan"),
        "E.kawai": ("p. 4", "and coworkers [16]")}),
    "hong2016": ("https://eutils.ncbi.nlm.nih.gov/entrez/eutils/efetch.fcgi?db=pmc&id=4795654&rettype=xml",
                 "40fb21feccd2145fbd95384aa889524d28e1e97f7f075cf04b89838183289cbf", {
        "H.abstract": ("Abstract", "within 2 SDs"),
        "H.area": ("Results, paragraph after Figure 3", "total area of the hysteresis curves"),
        "H.set": ("Results, paragraph before Figure 4", "4.2 ± 0.9"),
        "H.kT1": ("Results, paragraph before Figure 4", "1.0 ± 0.22"),
        "H.trials": ("Results, paragraph before Figure 4", "five trials"),
        "H.five": ("Results, paragraph before Figure 4", "6.09 ± 1.43"),
        "H.kT2": ("Results, paragraph before Figure 4", "1.45 ± 0.35"),
        "H.quad": ("Results, paragraph before Figure 4", "combining in quadrature"),
        "H.within": ("Discussion, first paragraph", "within 2 SDs of the value")}),
    "gaudenzi2017": (ARX + "1703.04607v2", "d620f5cd8404ad43e5080a3af6fb01abc08ff0b74e4518ac7ae71bac53679036", {
        "M.work": ("p. 1, abstract", "measure the work"),
        "M.crystal": ("p. 1", "Fe8 molecular"),
        "M.heat": ("p. 2", "quantifies the heat dissipated"),
        "M.temp": ("p. 2", "T = 1 K"),
        "M.sigma": ("p. 3", "1σ"),
        "M.squid": ("p. 3", "T = 2 K"),
        "M.w24": ("p. 3", "1.74761 ± 0.28107"),
        "M.w13": ("p. 3", "5.6481 ± 1.7712"),
        "M.total": ("p. 3", "1.1828 ± 0.3322"),
        "M.limit": ("p. 3", "0.9570")}),
}
# Published versions that were not read, and the text read in their place.
UNREAD = {
    "jun_prl": ("https://doi.org/10.1103/PhysRevLett.113.190601", "jun2014"),
    "gavrilov_prl": ("https://doi.org/10.1103/PhysRevLett.117.200601", "gavrilov2016"),
    "dago_prl": ("https://doi.org/10.1103/rw6w-bskc", "dago2026"),
    "gaudenzi_natphys": ("https://doi.org/10.1038/s41567-018-0070-7", "gaudenzi2017"),
    "berut2012": ("https://doi.org/10.1038/nature10872", "berut2015"),
}

# Every figure used, as printed: value, quoted error, and the statement that carries it.
FIGURES = {
    "jun_full": ("0.71", "0.03", "J.table"), "jun_none": ("0.05", "0.03", "J.table"),
    "gb_sym": ("0.72", "0.08", "G.sym"), "gb_large": ("0.25", "0.07", "G.large"),
    "dago_work": ("0.53", "0.005", "D.work"), "dago_heat": ("0.54", "0.02", "D.work"),
    "dago_ratio": ("0.78", None, "D.teff"), "dago_floor": ("0.54", None, "D.leff"),
    "hong_five_zj": ("6.09", "1.43", "H.five"), "hong_five": ("1.45", "0.35", "H.kT2"),
    "hong_set_zj": ("4.2", "0.9", "H.set"), "hong_set": ("1.0", "0.22", "H.kT1"),
    "spin_gain": ("1.74761", "0.28107", "M.w24"), "spin_return": ("5.6481", "1.7712", "M.w13"),
    "spin_total": ("1.1828", "0.3322", "M.total"), "spin_floor": ("0.9570", None, "M.limit"),
    "bead_constant": ("0.72", None, "B.const"), "bead_slope": ("8.15", None, "B.fit"),
    "bead_point_error": ("0.15", None, "B.err"), "bead_radius": ("1.00", "0.05", "B.bead"),
}

# The match table. Each sentence of the row has a verdict. Joined in order the
# sentences must reproduce the row, so an edited row no longer matches.
KIND = {"k1": "supported with qualification", "k2": "supported"}
ROWS = {
    "reviewed": ("66ef74d4300e44fd2eda1008f9da30f4314f4094633dd84e64d397842aac512a", {
        "s1": "supported with qualification", "s2": "not supported as written",
        "s3": "supported with qualification", "s4": "supported", "s5": "supported with qualification",
        "s6": "supported with qualification", **KIND}),
    "replacement": ("800091c4fd5af10242913d8efbe8115db7b9114f51b372fcd5c9a3068a5d6f9e", {
        "s1": "supported with qualification", "n2": "supported with qualification", "n3": "supported",
        "s4": "supported", "s5": "supported with qualification", "s6": "supported with qualification", **KIND}),
}
Q, S, N = "supported with qualification", "supported", "not supported as written"
PASSAGES = {"P1": S, "P2": Q, "P3": S, "P4": Q, "P5": N, "P6": S, "P7": S, "P8": Q, "P9": Q, "P10": N,
            "P11": S, "P12": S, "P13": Q, "P14": Q, "P15": N, "P16": S, "P17": S, "P18": N, "P19": N,
            "P20": S, "P21": S, "P22": Q, "P23": S, "P24": Q, "P25": S, "P26": S, "P27": Q, "P28": Q,
            "P29": S, "P30": Q, "P31": S}


def fail(message):
    raise ValueError(message)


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
    if set(data["unread_versions"]) != UNREAD.keys():
        fail("The list of unread versions differs")
    for name, (link, stand_in) in UNREAD.items():
        item = data["unread_versions"][name]
        if item["link"] != link or item["stands_in"] != stand_in or not item["reason"]:
            fail(f"{name} is recorded as unread")


def check_figures(data):
    fragments = {key: entry["fragment"] for item in data["sources"].values()
                 for key, entry in item["statements"].items()}
    if set(data["figures"]) != FIGURES.keys():
        fail("The list of figures differs")
    for name, (value, error, key) in FIGURES.items():
        item = data["figures"][name]
        if (item["value"], item["error"], item["statement"]) != (value, error, key) or not item["unit"]:
            fail(f"Figure {name} differs")
        # The digits must be in the fragment that locates them.
        if value not in fragments[key] or (error and error not in fragments[key]):
            fail(f"Figure {name} is not in its passage")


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
            if part["verdict"] != verdicts[part["id"]] or part["verdict"] not in VERDICTS or not part["note"]:
                fail(f"Verdict for {part['id']} differs")
            if not part["statements"] or not set(part["statements"]) <= known:
                fail(f"{part['id']} cites a passage outside the record")
    if N in ROWS["replacement"][1].values():
        fail("The replacement repeats an unsupported sentence")
    passages = {p["id"]: p for p in data["book"]}
    if set(passages) != PASSAGES.keys() or len(passages) != len(data["book"]):
        fail("Book passages differ")
    for key, verdict in PASSAGES.items():
        entry = passages[key]
        if entry["verdict"] != verdict or not entry["statements"] or not set(entry["statements"]) <= known:
            fail(f"Book passage {key} differs")
        if (verdict == N) != ("replacement" in entry):
            fail(f"Book passage {key} needs exactly one replacement when unsupported")
        if "addition" in entry and verdict != Q:
            fail(f"Book passage {key} carries an addition without a qualification")


def comparisons(figures):
    """Every comparison the chapter makes, and those the review adds, from the printed figures."""
    get = lambda name: float(figures[name]["value"])
    err = lambda name: float(figures[name]["error"])
    ln2 = log(2)
    bound = lambda p: ln2 + sum(q * log(q) for q in (p, 1 - p) if q)
    found = {}

    def need(name, truth, value):
        if not truth:
            fail(f"Comparison {name} fails")
        found[name] = round(value, 4)

    need("ln 2 to three places", round(ln2, 3) == 0.693, ln2)
    # Jun, Gavrilov and Bechhoefer. Full erasure sits within its error of ln 2.
    need("jun full erasure against ln 2", abs(get("jun_full") - ln2) <= err("jun_full"), get("jun_full") - ln2)
    # Without the tilt: outside one error of zero, inside two, as the chapter says.
    need("jun no erasure within two errors of zero",
         err("jun_none") < get("jun_none") <= 2 * err("jun_none"), get("jun_none") / err("jun_none"))
    # Gavrilov and Bechhoefer. The symmetric trap matches ln 2; the larger well is well below it.
    need("unequal wells, symmetric against ln 2", abs(get("gb_sym") - ln2) <= err("gb_sym"), get("gb_sym") - ln2)
    below = (ln2 - get("gb_large")) / err("gb_large")
    need("unequal wells, larger well below ln 2", below > 5, below)
    need("unequal wells, smaller than the symmetric figure",
         get("gb_large") + err("gb_large") < get("gb_sym") - err("gb_sym"), get("gb_sym") - get("gb_large"))
    predicted = ln2 - log(2) / 2  # their equation 1 at a size ratio of two
    need("unequal wells, larger well against equation 1",
         abs(get("gb_large") - predicted) <= 2 * err("gb_large"), predicted)
    # Dago and Bellon. Below ln 2 by many errors; near the floor at 0.78 of room temperature.
    need("loop work below ln 2", (ln2 - get("dago_work")) / err("dago_work") > 30,
         (ln2 - get("dago_work")) / err("dago_work"))
    floor = get("dago_ratio") * ln2
    need("loop floor at the effective temperature", round(floor, 2) == get("dago_floor"), floor)
    need("the chapter's product", round(get("dago_ratio") * 0.693, 2) == 0.54, get("dago_ratio") * 0.693)
    gap = (floor - get("dago_work")) / err("dago_work")
    need("loop work near that floor", 2 < gap < 2.5 and floor - get("dago_work") < 0.02, gap)
    need("loop heat at that floor", abs(get("dago_heat") - floor) <= err("dago_heat"), get("dago_heat") - floor)
    need("loop work over ln 2", round(get("dago_work") / ln2, 2) == 0.76, get("dago_work") / ln2)
    # Hong and colleagues. The chapter's own division, and the same in zeptojoules.
    ratio = (get("hong_five") - ln2) / err("hong_five")
    need("magnetic bits, five trials", round(ratio, 2) == 2.16 and ratio > 2, ratio)
    kt300 = 1.380649e-23 * 300 / 1e-21  # zJ
    need("kT ln 2 at 300 K in zJ", 2.8 <= kt300 * ln2 < 2.9, kt300 * ln2)
    need("magnetic bits, five trials in zJ",
         (get("hong_five_zj") - kt300 * ln2) / err("hong_five_zj") > 2,
         (get("hong_five_zj") - kt300 * ln2) / err("hong_five_zj"))
    # Divided by kT at 300 K the five-trial figure is 1.47, against the 1.45 printed; the error agrees.
    need("magnetic bits, zJ to kT", 0.02 <= get("hong_five_zj") / kt300 - get("hong_five") < 0.03
         and round(err("hong_five_zj") / kt300, 2) == err("hong_five"), get("hong_five_zj") / kt300)
    need("magnetic bits, set of runs", (get("hong_set") - ln2) / err("hong_set") < 2,
         (get("hong_set") - ln2) / err("hong_set"))
    need("magnetic bits, set of runs in zJ", round(get("hong_set_zj") / kt300, 1) == get("hong_set")
         and round(err("hong_set_zj") / kt300, 2) == err("hong_set"), get("hong_set_zj") / kt300)
    # Gaudenzi and colleagues, in units of 1e-16 erg.
    total = get("spin_gain") - get("spin_return") / 10
    spread = hypot(err("spin_gain"), err("spin_return") / 10)
    need("molecular spins, sum", round(total, 4) == get("spin_total"), total)
    need("molecular spins, combined error", round(spread, 4) == err("spin_total"), spread)
    k_erg = 1.380649  # Boltzmann's constant in 1e-16 erg per kelvin
    need("molecular spins, kT ln 2 at 1 K", round(k_erg * ln2, 4) == get("spin_floor"), k_erg * ln2)
    need("molecular spins against the floor",
         0 < get("spin_total") - get("spin_floor") <= err("spin_total"),
         (get("spin_total") - get("spin_floor")) / err("spin_total"))
    need("molecular spins in kT", round(get("spin_total") / k_erg, 2) == 0.86, get("spin_total") / k_erg)
    need("molecular spins, error in kT", round(err("spin_total") / k_erg, 2) == 0.24, err("spin_total") / k_erg)
    # Bérut, Petrosyan and Ciliberto.
    need("glass bead, fitted constant against ln 2",
         abs(get("bead_constant") - ln2) < get("bead_point_error"), get("bead_constant") - ln2)
    need("glass bead, about two micrometres across", round(2 * get("bead_radius")) == 2, 2 * get("bead_radius"))
    # The two work bounds.
    need("bound at one half", abs(bound(0.5)) < 1e-12, bound(0.5))
    need("bound at nine in ten", round(bound(0.9), 3) == 0.368, bound(0.9))
    need("bound on successful paths", round(log(2 * 0.9), 3) == 0.588, log(1.8))
    need("bound at certainty", bound(1.0) == ln2, bound(1.0))
    return found


def validate(data):
    if data["obligation"] != "L-73g" or data["read_on"] != READ_ON or data["ledger"] != LEDGER:
        fail("Wrong obligation, date or ledger")
    check_sources(data)
    check_figures(data)
    check_rows(data)
    return comparisons(data["figures"])


def open_clauses(data, label):
    row = data["rows"][label]
    return [p["id"] for p in row["claim"] + row["evidence"] if p["verdict"] == N]


def check_ledger(data, ledger):
    """Return which recorded row the ledger now prints."""
    found = [line for line in ledger.splitlines() if line.startswith("| 73g |")]
    if len(found) != 1:
        fail("Row 73g is missing or repeated")
    for label, row in data["rows"].items():
        if row["text"] == found[0]:
            return label
    fail("Row 73g changed: read it against the sources again")


def check_book(data, book):
    """Return the passages the book still prints in the form the sources do not support."""
    waiting = []
    for entry in data["book"]:
        if entry["text"] in book:
            if "replacement" in entry:
                waiting.append(entry["id"])
        elif entry.get("replacement", "") not in book or "replacement" not in entry:
            fail(f"Book passage {entry['id']} changed: read it against the sources again")
    return waiting


def page_text(body, page):
    with tempfile.TemporaryDirectory() as room:
        name = Path(room) / "source.pdf"
        name.write_bytes(body)
        return check_output(["pdftotext", "-q", "-f", str(page), "-l", str(page), str(name), "-"]).decode()


def fetch(link):
    try:
        return check_output(["curl", "-sSfL", "--max-time", "120", link])
    except CalledProcessError as error:
        fail(f"Could not fetch {link}: curl exit {error.returncode}")


def online(data):
    """Fetch every source again and compare digest and fragments."""
    flat = lambda text: " ".join(unicodedata.normalize("NFC", text).split())
    for name, (link, digest, _) in SOURCES.items():
        body = fetch(link)
        if sha256(body).hexdigest() != digest:
            fail(f"Fetched file differs for {name}")
        for key, entry in data["sources"][name]["statements"].items():
            if "pdf_page" in entry:
                text = page_text(body, entry["pdf_page"])
            else:
                text = re.sub(r"<[^>]+>", " ", body.decode()).replace("&amp;", "&")
            if flat(entry["fragment"]) not in flat(text):
                fail(f"{key} was not found at {entry['where']}")


def main(argv=None):
    """Return 0 when row and book agree with the sources, 2 when the record holds and sentences remain open."""
    parser = argparse.ArgumentParser()
    parser.add_argument("--online", action="store_true")
    args = parser.parse_args(argv)
    data = json.loads((HERE / "passages.json").read_text(encoding="utf-8"))
    found = validate(data)
    label = check_ledger(data, (ROOT / LEDGER).read_text(encoding="utf-8"))
    waiting = check_book(data, (ROOT / BOOK).read_text(encoding="utf-8"))
    if args.online:
        online(data)
    row = open_clauses(data, label)
    print(f"Checked the passage record for L-73g against the {label} row and {len(found)} comparisons.")
    print("Row sentences the sources do not support as written:", ", ".join(row) or "none")
    print("Book sentences the sources do not support as written:", ", ".join(waiting) or "none")
    return 2 if row or waiting else 0


if __name__ == "__main__":
    raise SystemExit(main())
