"""Review L-T24 and spec:hard against the passages read. Use --online to refetch the files."""
import argparse
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]

# A fragment identifies a passage. It is never a substitute for the text.
LIMIT = 100
VERDICTS = ("format", "supported", "supported with qualification", "not supported")
STATUSES = ("read", "read in part", "not read")
START, END = "<!-- table:start -->", "<!-- table:end -->"
ROW = "monograph/checks/proof_map.md"
BOOK = "monograph/monograph.tex"
SPEC = "monograph/thiele_machine_math_spec.tex"
VISIT = "monograph/visit_decision.tex"
CLAIMS = ("L-T24", "X:thiele_machine_math_spec:spec:hard", "visit_decision")


def flat(text):
    return " ".join(text.split())


def claim_texts(root=ROOT):
    """The current wording of the two claims and of the passage both editions share."""
    rows = [line for line in (root / ROW).read_text().splitlines() if line.startswith("| T24 |")]
    spec = (root / SPEC).read_text()
    head = "\\begin{proposition}[Deciding it for every graph]\\label{spec:hard}"
    tail = "\\end{proposition}"
    if len(rows) != 1 or spec.count(head) != 1:
        raise ValueError("T24 or spec:hard is missing or repeated")
    block = spec[spec.index(head):]
    block = block[:block.index(tail) + len(tail)]
    return {CLAIMS[0]: flat(rows[0]), CLAIMS[1]: flat(block),
            CLAIMS[2]: flat((root / VISIT).read_text())}


def match(text, clauses):
    """Does the text consist of the clauses in order, each as reviewed or as proposed?"""
    def walk(pos, k):
        if k == len(clauses):
            return pos == len(text) + 1
        for option in [clauses[k]["text"], *clauses[k].get("proposed", [])]:
            end = pos + len(option)
            if text.startswith(option, pos) and text[end:end+1] in ("", " ") and walk(end+1, k+1):
                return True
        return False
    return walk(0, 0)


def passage_ids(data):
    return {f"{name}:{key}" for name, source in data["sources"].items()
            for key in source["passages"]}


def check_sources(data):
    if data.get("read") != "2026-12-17" or not isinstance(data.get("sources"), dict):
        raise ValueError("Missing reading date or sources")
    required = {"chan-arxiv-v1", "chan-focs-author-copy", "demaine-liu-arxiv-v1", "glt-siam-1980"}
    if set(data["sources"]) != required:
        raise ValueError("Incomplete source inventory")
    for name, source in data["sources"].items():
        for field in ("citation", "link", "version", "status", "passages"):
            if field not in source:
                raise ValueError(f"{name} lacks {field}")
        if source["status"] not in STATUSES or not source["link"].startswith("https://"):
            raise ValueError(f"Unknown status or link for {name}")
        if source["status"] == "not read":
            # Nothing may be quoted from a text that was not opened.
            if source["passages"] or "sha256" in source or len(source.get("attempts", [])) < 3:
                raise ValueError(f"{name} was not read and cannot supply passages")
            if not set(source.get("known_through", [])) <= passage_ids(data) or not source.get("known_through"):
                raise ValueError(f"{name} needs the passages that report it")
            continue
        if (not {"sha256", "fetch", "bytes", "pages", "read"} <= set(source)
                or len(bytes.fromhex(source["sha256"])) != 32
                or not source["fetch"].startswith("https://")
                or source["bytes"] <= 0 or source["pages"] <= 0 or not source["passages"]):
            raise ValueError(f"Incomplete file record for {name}")
        for key, item in source["passages"].items():
            if set(item) != {"where", "page", "fragment", "says"}:
                raise ValueError(f"Malformed passage {name}:{key}")
            if not 1 <= item["page"] <= source["pages"] or not item["where"] or not item["says"]:
                raise ValueError(f"Bad location for {name}:{key}")
            if not 8 <= len(item["fragment"]) <= LIMIT:
                raise ValueError(f"Fragment length for {name}:{key}")
    for name in ("chan-arxiv-v1", "chan-focs-author-copy"):
        if data["sources"][name]["status"] != "read":
            raise ValueError("The cited paper must have been read")
    if data["sources"]["glt-siam-1980"]["status"] == "read":
        raise ValueError("A reading of the 1980 paper needs its own file record and a new review")


def check_entry(item, known, label):
    if item.get("verdict") not in VERDICTS or not item.get("id") or not item.get("text"):
        raise ValueError(f"Malformed entry {label}")
    cited = item.get("passages", [])
    if not set(cited) <= known:
        raise ValueError(f"Unknown passage in {label}")
    if item["verdict"] == "format":
        return set()
    if not cited and not item.get("argued"):
        raise ValueError(f"No basis recorded for {label}")
    if item["verdict"] != "supported" and not item.get("qualification"):
        raise ValueError(f"{label} needs its qualification stated")
    if item["verdict"] == "not supported" and not item.get("proposed"):
        raise ValueError(f"{label} needs a replacement")
    return set(cited)


def check_claims(data, texts):
    known, used = passage_ids(data), set()
    if tuple(data["claims"]) != CLAIMS or set(texts) != set(CLAIMS):
        raise ValueError("The review covers exactly T24, spec:hard and the shared passage")
    for name, claim in data["claims"].items():
        ids = [clause.get("id") for clause in claim["clauses"]]
        if len(set(ids)) != len(ids):
            raise ValueError(f"Repeated clause in {name}")
        for clause in claim["clauses"]:
            used |= check_entry(clause, known, f"{name} {clause.get('id')}")
        if not match(texts[name], claim["clauses"]):
            raise ValueError(f"The wording of {name} differs from the wording reviewed")
    return used


def check_context(data, root=ROOT):
    known, used, files = passage_ids(data), set(), {}
    for item in data["context"]:
        used |= check_entry(item, known, item.get("id"))
        if item["file"] not in files:
            files[item["file"]] = flat((root / item["file"]).read_text())
        if not any(option in files[item["file"]]
                   for option in [item["text"], *item.get("proposed", [])]):
            raise ValueError(f"{item['id']} is absent from {item['file']}")
    return used


def check_ledger(texts, root=ROOT):
    """The printed ledger line must say what the proof-map row says."""
    cells = [cell.strip() for cell in texts[CLAIMS[0]].strip("|").split(" | ")]
    if len(cells) != 7 or cells[:2] != ["T24", "22"]:
        raise ValueError("Unexpected shape of row T24")
    lines = [line for line in (root / BOOK).read_text().splitlines() if line.startswith("T24.")]
    plain = [line.replace("$S$", "S").replace('\\"o', "ö") for line in lines]
    if plain != [f"T24.\\enspace {cells[2]} & {cells[3]} & {cells[1]} \\\\"]:
        raise ValueError("The printed ledger and the proof map disagree on T24")


def check_pins(data, root=ROOT):
    if set(data["pins"]) != {"research/frame/VisitReduction.lean", "tests/test_visit_reduction.py"}:
        raise ValueError("Unexpected pinned files")
    for name, digest in data["pins"].items():
        if sha256((root / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"{name} changed after the review")


def table(data):
    rows = ["| Clause | Begins | Verdict | Passages |", "|---|---|---|---|"]
    entries = [(f"{name} {clause['id']}", clause)
               for name, claim in data["claims"].items() for clause in claim["clauses"]]
    entries += [(item["id"], item) for item in data["context"]]
    for label, item in entries:
        if item["verdict"] == "format":
            continue
        begins = " ".join(item["text"].replace("|", "").split()[:6])
        basis = ", ".join(item.get("passages", [])) or "argued in the repository"
        rows.append(f"| {label} | `{begins}` … | {item['verdict']} | {basis} |")
    return "\n".join(rows)


def check_readme(data, text):
    if START not in text or END not in text:
        raise ValueError("The README lacks the clause table")
    if text.split(START)[1].split(END)[0].strip() != table(data):
        raise ValueError("The README table differs from the passage record")
    for name, source in data["sources"].items():
        if source.get("sha256", source["link"]) not in text:
            raise ValueError(f"The README does not identify {name}")


def validate(data, texts=None, root=ROOT, readme=None):
    check_sources(data)
    texts = claim_texts(root) if texts is None else texts
    used = check_claims(data, texts) | check_context(data, root)
    for source in data["sources"].values():
        used |= set(source.get("known_through", []))
    if used != passage_ids(data):
        raise ValueError("A recorded passage supports no clause")
    check_ledger(texts, root)
    check_pins(data, root)
    check_readme(data, (HERE / "README.md").read_text() if readme is None else readme)


def fetch(url):
    return subprocess.check_output(["curl", "-sSfL", "--max-time", "180", url])


def scan(name, source, raw):
    """Compare a file with the record: the digest first, then each fragment on its page."""
    if sha256(raw).hexdigest() != source["sha256"] or len(raw) != source["bytes"]:
        raise ValueError(f"Wrong edition of {name}")
    pages = subprocess.check_output(["pdftotext", "-layout", "-", "-"], input=raw).decode().split("\f")
    for key, item in source["passages"].items():
        if item["fragment"] not in flat(pages[item["page"] - 1]):
            raise ValueError(f"{name}:{key} is not on page {item['page']}")


def check_files(data, files=None, get=fetch):
    if files is not None and not set(files) <= set(data["sources"]):
        raise ValueError("Unknown source name")
    for name, source in data["sources"].items():
        if source["status"] == "not read":
            continue
        if files is None:
            scan(name, source, get(source["fetch"]))
        elif name in files:
            scan(name, source, Path(files[name]).read_bytes())


# Finite illustrations. A graph is a tuple of predecessor masks in the
# convention of the paper: a vertex with no predecessor may be placed at any
# time. The book adds a free, permanently held row below such vertices.

def boards(graph, stock, standard=False):
    reached, pending = {0}, [0]
    while pending:
        board = pending.pop()
        for v, inputs in enumerate(graph):
            held = board >> v & 1
            if inputs & ~board and not (standard and held):
                continue
            new = board ^ (1 << v)
            if new.bit_count() <= stock and new not in reached:
                reached.add(new)
                pending.append(new)
    return reached


def price(graph, target, alone, standard=False):
    bit = 1 << target
    for stock in range(len(graph) + 1):
        found = boards(graph, stock, standard)
        if bit in found if alone else any(board & bit for board in found):
            return stock
    raise ValueError("Every vertex can be held with as many pennies as vertices")


def marked(graph, stock, marks, target):
    """Reach the target with a mark budget, as in the search spec:hard describes."""
    reached, pending = {(0, 0)}, [(0, 0)]
    while pending:
        board, spent = pending.pop()
        if board >> target & 1:
            return True
        for v, inputs in enumerate(graph):
            free = not inputs & ~board
            cost = spent + (board >> v & 1 and not free)
            if not board >> v & 1 and not free or cost > marks:
                continue
            state = board ^ (1 << v), cost
            if state[0].bit_count() <= stock and state not in reached:
                reached.add(state)
                pending.append(state)
    return False


def trip(graph, stock, a, b, j):
    """The halving test of the shared passage: a trip of at most 2^j moves."""
    if j == 0:
        change = a ^ b
        if not change:
            return True
        if change & (change - 1) or max(a, b).bit_count() > stock:
            return False
        return not graph[change.bit_length() - 1] & ~a
    return any(middle.bit_count() <= stock and trip(graph, stock, a, middle, j-1)
               and trip(graph, stock, middle, b, j-1) for middle in range(1 << len(graph)))


def tree(h):
    # Heap order with the root last, so that leaves come first.
    n = 2**(h+1) - 1
    return tuple(0 if i < 2**h else 1 << (2*i - n - 1) | 1 << (2*i - n) for i in range(n))


def pyramid(h):
    index, masks = {}, []
    for row in range(h + 1):
        for i in range(h + 1 - row):
            index[row, i] = len(masks)
            masks.append(0 if row == 0 else 1 << index[row-1, i] | 1 << index[row-1, i+1])
    return tuple(masks)


def ordered(n):
    return product(*(range(1 << i) for i in range(n)))


def cases():
    # Calibrate the rules against values stated in the full version.
    g = [0, 0]
    while g[-1] < 8:
        g.append(2**(g[-1] + len(g) - 2) + g[-1])
    if g[1:4] != [0, 1, 5]:
        raise ValueError("The recursion of Theorem 3.3")
    inverse = lambda h: next(d for d in range(1, len(g)) if g[d] >= h)
    for h in range(1, 8):
        path = tuple(0 if i == 0 else 1 << (i-1) for i in range(h + 1))
        if price(path, h, True) != h.bit_length() + 1:
            raise ValueError("Lemma 5.4 for paths")
    for h in (1, 2, 3):
        for graph in (tree(h), pyramid(h)):
            if price(graph, len(graph) - 1, True) != h + inverse(h):
                raise ValueError("Theorem 3.3 for small trees and pyramids")
    line = (0, 1, 2)
    if (price(line, 2, False), price(line, 2, True), price(line, 2, True, True)) != (2, 3, 2):
        raise ValueError("The three-place line separates the two endpoints")
    count = tight = 0
    for n in range(1, 5):
        for graph in ordered(n):
            rows = [boards(graph, s) for s in range(n + 1)]
            plain = [boards(graph, s, True) for s in range(n + 1)]
            for target in range(n):
                bit = 1 << target
                visit = next(s for s in range(n + 1) if any(x & bit for x in rows[s]))
                alone = next(s for s in range(n + 1) if bit in rows[s])
                black = next(s for s in range(n + 1) if any(x & bit for x in plain[s]))
                if not black <= visit <= alone <= visit + 1:
                    raise ValueError("One spare penny")
                for s in range(n + 1):
                    # Free removals clear every other vertex in the ordinary game.
                    if (bit in plain[s]) != any(x & bit for x in plain[s]):
                        raise ValueError("Ordinary visits and clean finishes")
                    if (alone <= s or alone >= s + 2) and (visit <= s) != (alone <= s):
                        raise ValueError("A gap of two transfers to a visit")
                    # No marks is the reversible game. Enough marks is the ordinary one.
                    if (marked(graph, s, 0, target) != (visit <= s)
                            or marked(graph, s, 2**n, target) != (black <= s)
                            or marked(graph, s, 1, target) < marked(graph, s, 0, target)):
                        raise ValueError("The mark budget joins the two games")
                tight += alone == visit + 1
                count += 1
            # Padding: a new sink over the old answer and stock-2 fresh sources.
            for stock in range(2, n + 1):
                pads = stock - 2
                top = 1 << (n-1) | ((1 << pads) - 1) << n
                joined = graph + (0,) * pads + (top,)
                if top.bit_count() != stock - 1:
                    raise ValueError("The new sink has stock-1 inputs")
                if ((1 << (n-1)) in rows[stock]) != any(x >> (n+pads) & 1
                                                         for x in boards(joined, stock)):
                    raise ValueError("Padding")
            if (1 << (n-1)) in rows[0] or ((1 << (n-1)) in rows[1]) != (graph[n-1] == 0):
                raise ValueError("Stocks zero and one")
    if count != 1 + 4 + 24 + 256 or not tight:
        raise ValueError("Unexpected number of small cases")
    for n in range(1, 4):
        for graph in ordered(n):
            for stock in range(n + 1):
                found = boards(graph, stock)
                for b in range(1 << n):
                    if trip(graph, stock, 0, b, n) != (b in found):
                        raise ValueError("Halving the trip")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--online", action="store_true", help="refetch every file that was read")
    parser.add_argument("--pdf", action="append", default=[], metavar="SOURCE=PATH",
                        help="check a local copy of one source instead")
    parser.add_argument("--table", action="store_true", help="print the clause table and stop")
    args = parser.parse_args()
    data = json.loads((HERE / "passages.json").read_text())
    if args.table:
        print(table(data))
        return
    validate(data)
    cases()
    if args.online:
        check_files(data)
    elif args.pdf:
        check_files(data, dict(item.split("=", 1) for item in args.pdf))
    print("Checked the passage record and clause tables for L-T24 and spec:hard.")


if __name__ == "__main__":
    main()
