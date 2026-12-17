"""Review 108a, 108b and the consequences remark against the collapse papers.

Without a flag the script checks the passage record, the match table
against the printed text, and the finite calculations. Use --online to
fetch the arXiv source files again and compare them with the record.
"""
import argparse
from fractions import Fraction as F
from hashlib import sha256
import io
import json
import math
from pathlib import Path
import re
import tarfile
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
ROW_A, ROW_B = "L-108a", "L-108b"
REMARK = "X:thiele_machine_math_spec:spec:thesis-consequences"
KEYS = (ROW_A, ROW_B, REMARK)
VERDICTS = ("supported", "supported with qualification", "not supported")
PLACES = {"row", "kind", "chapter", "sources-entry", "remark", "remark-kind"}
READ_ON = "2026-12-17"

# arXiv link and SHA-256 of each TeX file that was read.
SOURCES = {
    "carlesso2022": ("https://arxiv.org/abs/2203.04231v1", {
        "preprint-arxiv.tex": "5b9498fbb6cf84373ef2c955e8367259f2deb830e529d4ea3da88ebf744a9b4d"}),
    "xenon2026": ("https://arxiv.org/abs/2506.05507v2", {
        "main.tex": "4f66b70bc4cc2376176c0c8a40357b89d95c300cecdb36afd2fb7526315b1cad",
        "supplemental.tex": "440fc64d9ad0fc0c6d37547afdaaa706a78083ecadc82960733da176bf0e1126",
        "authors.tex": "11d2bee253086b81076ebbde0f84de0d18b03dbedf4d231c71a9985b8000c05b"}),
    "xenon2025v1": ("https://arxiv.org/abs/2506.05507v1", {
        "main.tex": "872dabed5cd0c23a2c61c158e8aa66b31b538d52c74de1edd8b376a00b2cd1dd"}),
    "smirne2015": ("https://arxiv.org/abs/1408.6446v2", {
        "csl-d-bis.tex": "4a882d6544c8c1c89f834e20470ab8f87daa39db3dcd29d1448e54895c213a07"}),
    "allori2007": ("https://arxiv.org/abs/quant-ph/0603027v4", {
        "bmgrw.tex": "e23288d3278c4f656dd231afd61579d1b824716133a56d2ed4308627b54f8c9c"}),
}

# One-based line in the TeX file and words that the saved fragment must hold.
PINS = {
    "C-eq1": ("carlesso2022", 129, r"\frac{1}{2}\int"),
    "C-avg": ("carlesso2022", 136, r"\mathbb{E}"),
    "C-eq2": ("carlesso2022", 140, r"[\hat{M}({\bf x}), [\hat{M}({\bf y}) , \hat \rho_t]]"),
    "C-eq2-sign": ("carlesso2022", 140, r"+   \int"),
    "C-expect": ("carlesso2022", 144, "expectation values"),
    "C-models": ("carlesso2022", 151, "CSL and the DP model"),
    "C-grw": ("carlesso2022", 152, "10^{-16}"),
    "C-heat": ("carlesso2022", 198, "heating"),
    "C-xray": ("carlesso2022", 247, "radiate"),
    "C-white": ("carlesso2022", 340, "white noise"),
    "C-isolated": ("carlesso2022", 340, "otherwise isolated system"),
    "C-T0": ("carlesso2022", 340, "thermalizes to a temperature $T_{0}$"),
    "C-widens": ("carlesso2022", 340, "parameter space widens"),
    "C-ref90": ("carlesso2022", 1109, "Dissipative continuous spontaneous"),
    "X-markov-abs": ("xenon2026", 65, "Markovian"),
    "X-abs": ("xenon2026", 66, "values in the originally proposed parameter ranges are experimentally excluded"),
    "X-white": ("xenon2026", 80, "white stochastic noise"),
    "X-grw": ("xenon2026", 81, "order of magnitude"),
    "X-null": ("xenon2026", 123, "no significant excess"),
    "X-limit": ("xenon2026", 123, "3.0e-3"),
    "X-sigma": ("xenon2026", 124, "9.1"),
    "X-range": ("xenon2026", 124, "originally proposed by GRW"),
    "X-summary": ("xenon2026", 139, "white noise field"),
    "X-wider": ("xenon2026", 141, "remains to be probed for colored or dissipative model extensions"),
    "X-supp": ("xenon2026", 19, "Markovian CSL emission rate"),
    "X-authors": ("xenon2026", 1, "Aprile"),
    "X1-abs": ("xenon2025v1", 65, "The original values proposed"),
    "X1-sigma": ("xenon2025v1", 119, "9.4"),
    "S-eq1": ("smirne2015", 152, r"\frac{\gamma}{2 m^2_0}"),
    "S-orig": ("smirne2015", 167, "originally proposed values"),
    "S-lambda": ("smirne2015", 194, "2.2"),
    "S-eq4": ("smirne2015", 247, "eq:sdecsld"),
    "S-eq6": ("smirne2015", 258, r"\frac{\hbar}{2 m_j v_{\eta}r_C}"),
    "S-eq7": ("smirne2015", 277, r"(1+k_{j}){\bf Q}+ 2 k_{j} {\bf P}"),
    "S-eq20": ("smirne2015", 431, r"\mbox{tr}"),
    "S-eq21": ("smirne2015", 438, r"\hat{\rho}(t)\hat{\mathbb{L}}^{\dag}"),
    "S-eq25": ("smirne2015", 490, r"L^2({\bf Q}, \hat{\bf P})"),
    "S-eq26": ("smirne2015", 494, r"(1+k) {\bf \mom}+ 2 k \hat{{\bf P}}"),
    "S-eq28": ("smirne2015", 528, "4 k"),
    "S-eq31": ("smirne2015", 544, r"\frac{3 \hbar^2}{16 k m r^2_C}"),
    "S-eq32": ("smirne2015", 556, r"\frac{\hbar v_{\eta}}{4 k_B r_C}"),
    "S-infinite": ("smirne2015", 560, "infinite temperature"),
    "S-gibbs": ("smirne2015", 565, "canonical Gibbs state"),
    "S-field": ("smirne2015", 585, "energy exchange with the noise field"),
    "S-cooled": ("smirne2015", 608, "is cooled"),
    "S-stationary": ("smirne2015", 928, "stationary solution"),
    "S-volume": ("smirne2015", 941, "finite volume"),
    "S-same": ("smirne2015", 948, "our dissipative CSL model"),
    "A-op": ("allori2007", 175, r"\Lambda_i (x)"),
    "A-jump": ("allori2007", 191, "^{1/2}"),
    "A-rate": ("allori2007", 204, r"r(x,i|\psi)=\lambda"),
}

# Claim, obligation, verdict, and whether a replacement is proposed.
TABLE = {
    "a1": (ROW_A, 1, False), "a2": (ROW_A, 0, False), "a3": (ROW_A, 1, False),
    "a4": (ROW_A, 1, True), "a5": (ROW_A, 1, True), "a6": (ROW_A, 1, True),
    "a7": (ROW_A, 1, False), "a8": (ROW_A, 0, False),
    "b1": (ROW_B, 1, False), "b2": (ROW_B, 1, False), "b3": (ROW_B, 1, False),
    "b4": (ROW_B, 1, True), "b5": (ROW_B, 1, True), "b6": (ROW_B, 0, False),
    "b7": (ROW_B, 0, False), "b8": (ROW_B, 2, True),
    "r0": (REMARK, 0, False), "r1": (REMARK, 0, False), "r2": (REMARK, 0, False),
    "r3": (REMARK, 1, False), "r4": (REMARK, 1, False), "r5": (REMARK, 0, False),
    "r6": (REMARK, 0, False), "r7": (REMARK, 0, False), "r8": (REMARK, 0, False),
    "r9": (REMARK, 1, False), "r10": (REMARK, 1, False), "r11": (REMARK, 0, False),
    "r12": (REMARK, 1, False), "r13": (REMARK, 0, False),
}

# Statements the remark cites, as SHA-256 of their text with single spaces.
CITED = {
    "spec:thiele-thesis": "03e514e026f0a933edc4024c936cf31637f36c9362cd6a99254e19d33c4fed7b",
    "spec:noisy": "bfa4e26504ba7c6512746198a94729e89fa7a7991390e03a46f424354fbf37ea",
    "spec:quantum": "7644803fa50d34a713fc7c4edb6c1b374b347976329292a864ef9faaace81071",
    "spec:outside-room": "e49592dd9191400173acbe3e6d5b08273b8928171a35948375cdb4524ca8cecf",
    "spec:thermal-floor": "dcf7da0b848806ebb80faa7c76c825c5a7180a19979ce586d4debb3e544214d0",
    "spec:cooling-test": "8e920195bc5daaa7d472acc3f99ef0f759c2fdd39dacf109bdf6c5392efb4d1e",
}
EQUAL_ENERGIES = "thermal state itself is uniform, as for equal energies"


# ---------------------------------------------------------------- record

def digest(text):
    return len(bytes.fromhex(text)) == 32


def validate(data):
    """Check the structure of the passage record and its pinned entries."""
    if data.get("read_on") != READ_ON:
        raise ValueError("The reading date differs")
    sources = data["sources"]
    if set(sources) != set(SOURCES):
        raise ValueError("Incomplete source inventory")
    seen = {}
    for name, (link, members) in SOURCES.items():
        item = sources[name]
        version = link.rsplit("v", 1)[1]
        if item["link"] != link or f"v{version}" not in item["version"]:
            raise ValueError(f"Version differs for {name}")
        if not item["archive"]["link"].endswith(link.split("/abs/")[1]) or not digest(item["archive"]["sha256"]):
            raise ValueError(f"Archive record differs for {name}")
        if "pdf" in item and not digest(item["pdf"]["sha256"]):
            raise ValueError(f"PDF record differs for {name}")
        if item["members"] != members:
            raise ValueError(f"File digests differ for {name}")
        if not all(item[field].strip() for field in ("authors", "title", "published")):
            raise ValueError(f"Attribution missing for {name}")
        for entry in item["statements"]:
            key = entry["id"]
            if key in seen or key not in PINS:
                raise ValueError(f"Unexpected statement {key}")
            source, line, words = PINS[key]
            fragment = entry["fragment"]
            if (source != name or entry["line"] != line or entry["member"] not in members
                    or words not in fragment or not 6 <= len(fragment) <= 110
                    or not entry["location"].strip() or not entry["says"].strip()):
                raise ValueError(f"Statement {key} differs")
            seen[key] = entry
    if set(seen) != set(PINS):
        raise ValueError("Incomplete statement inventory")
    derivations = {entry["id"]: entry for entry in data["derivations"]}
    if len(derivations) != len(data["derivations"]):
        raise ValueError("Repeated derivation")
    for entry in derivations.values():
        if entry["check"] not in CHECKS or not entry["title"].strip():
            raise ValueError(f"Derivation {entry['id']} has no calculation")
    if {entry["check"] for entry in derivations.values()} != set(CHECKS):
        raise ValueError("A calculation supports no derivation")
    claims = data["claims"]
    if [entry["id"] for entry in claims] != list(TABLE):
        raise ValueError("The match table has a different list of sentences")
    used = set()
    for entry in claims:
        key, verdict, replaced = TABLE[entry["id"]]
        if entry["key"] != key or entry["verdict"] != VERDICTS[verdict] or entry["where"] not in PLACES:
            raise ValueError(f"Verdict differs for {entry['id']}")
        if ("replacement" in entry) != replaced:
            raise ValueError(f"Replacement differs for {entry['id']}")
        if verdict and not entry.get("qualification", "").strip():
            raise ValueError(f"{entry['id']} needs its qualification")
        if verdict == 2 and not replaced:
            raise ValueError(f"{entry['id']} needs a replacement")
        if replaced and (not entry["replacement"].strip() or not entry.get("reason", "").strip()
                         or entry["replacement"] == entry["text"]):
            raise ValueError(f"{entry['id']} needs a replacement and its reason")
        if (entry["where"] == "sources-entry") != ("marker" in entry):
            raise ValueError(f"{entry['id']} has a misplaced marker")
        if "marker" in entry and entry["marker"] not in entry["replacement"]:
            raise ValueError(f"{entry['id']} has a marker outside its entry")
        for item in entry["evidence"]:
            if item not in seen and item not in derivations:
                raise ValueError(f"{entry['id']} cites unknown evidence {item}")
            used.add(item)
    idle = (set(seen) | set(derivations)) - used - {"X-authors"}
    if idle:
        raise ValueError("Evidence without a sentence: " + ", ".join(sorted(idle)))
    return data


def fetch(link):
    with urlopen(link, timeout=60) as reply:
        return reply.read()


def refetch(data, get=fetch):
    """Compare each TeX file in the arXiv source archive with the record."""
    for name, (_, members) in SOURCES.items():
        item = data["sources"][name]
        raw = get(item["archive"]["link"])
        with tarfile.open(fileobj=io.BytesIO(raw), mode="r:*") as archive:
            texts = {}
            for member in members:
                blob = archive.extractfile(member).read()
                if sha256(blob).hexdigest() != members[member]:
                    raise ValueError(f"Full text differs for {name}: {member}")
                texts[member] = blob.decode("utf8").splitlines()
        for entry in item["statements"]:
            if entry["fragment"] not in texts[entry["member"]][entry["line"] - 1]:
                raise ValueError(f"{entry['id']} is absent from line {entry['line']}")
        if sha256(raw).hexdigest() != item["archive"]["sha256"]:
            print(f"note: the archive for {name} was repacked; its TeX files agree")


# ------------------------------------------------------------ the text

def squeeze(text):
    return " ".join(text.split())


def environment(spec, label):
    at = spec.index("\\label{%s}" % label)
    start = spec.rindex("\\begin{", 0, at)
    name = spec[start + 7:spec.index("}", start)]
    close = "\\end{%s}" % name
    return squeeze(spec[start:spec.index(close, at) + len(close)])


def texts():
    return {
        "map": (ROOT / "monograph/checks/proof_map.md").read_text(encoding="utf8"),
        "book": (ROOT / "monograph/monograph.tex").read_text(encoding="utf8"),
        "spec": (ROOT / "monograph/thiele_machine_math_spec.tex").read_text(encoding="utf8"),
    }


def status(data, text=None):
    """Return the open corrections for each obligation, or raise if the text moved."""
    text = text or texts()
    claims = data["claims"]
    waiting = {key: [] for key in KEYS}

    def choose(entry, present):
        if "replacement" in entry and present(entry["replacement"]):
            return entry["replacement"]
        if present(entry["text"]):
            if "replacement" in entry:
                waiting[entry["key"]].append(entry["id"])
            return entry["text"]
        raise ValueError(f"Revisit the reading of {entry['key']}: {entry['id']} no longer matches the text")

    def under(key, place):
        return [entry for entry in claims if entry["key"] == key and entry["where"] == place]

    for key in (ROW_A, ROW_B):
        number = key[2:]
        rows = [line for line in text["map"].splitlines() if line.startswith(f"| {number} |")]
        if len(rows) != 1:
            raise ValueError(f"Revisit the reading of {key}: the row is missing")
        cells = [cell.strip() for cell in rows[0].split("|")[1:-1]]
        if len(cells) != 7:
            raise ValueError(f"Revisit the reading of {key}: the row has a different shape")
        chosen = [choose(entry, lambda t: t in cells[2]) for entry in under(key, "row")]
        if ". ".join(chosen) != cells[2]:
            raise ValueError(f"Revisit the reading of {key}: the row has a sentence outside the table")
        (kind,) = under(key, "kind")
        choose(kind, lambda t: t == cells[3])
        ledger = f"{number}.\\enspace {cells[2]} & {cells[3]} & {cells[1]} \\\\"
        if text["book"].splitlines().count(ledger) != 1:
            raise ValueError(f"Revisit the reading of {key}: the book's ledger differs from the proof map")
        for entry in under(key, "chapter"):
            choose(entry, lambda t: text["book"].count(t) == 1)
        for entry in under(key, "sources-entry"):
            if entry["marker"] not in text["book"]:
                waiting[key].append(entry["id"])

    spec = text["spec"]
    for label, expected in CITED.items():
        if sha256(environment(spec, label).encode()).hexdigest() != expected:
            raise ValueError(f"Revisit the reading of {REMARK}: {label} changed")
    if squeeze(spec).count(EQUAL_ENERGIES) != 1:
        raise ValueError(f"Revisit the reading of {REMARK}: the equal-energy example moved")
    found = re.fullmatch(r"\\begin\{remark\}\[What follows from it\]\\label\{spec:thesis-consequences\}"
                         r" \\kind\{([^{}]*)\} (.*) \\end\{remark\}",
                         environment(spec, "spec:thesis-consequences"))
    if not found:
        raise ValueError(f"Revisit the reading of {REMARK}: the remark has a different shape")
    (kind,) = under(REMARK, "remark-kind")
    choose(kind, lambda t: t == found.group(1))
    chosen = [choose(entry, lambda t: t in found.group(2)) for entry in under(REMARK, "remark")]
    if " ".join(chosen) != found.group(2):
        raise ValueError(f"Revisit the reading of {REMARK}: the remark has a sentence outside the table")
    return waiting


# -------------------------------------------------------- calculations
# Square matrices of fractions. A generator returns two real matrices:
# the collapse part, and the commutator [H, X] that the equation
# multiplies by -i/hbar. Both must vanish for the sum to vanish.

def zero(n):
    return [[F(0)] * n for _ in range(n)]


def eye(n):
    return [[F(int(i == j)) for j in range(n)] for i in range(n)]


def unit(n, i, j):
    out = zero(n)
    out[i][j] = F(1)
    return out


def mul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b))) for j in range(len(b[0]))] for i in range(len(a))]


def add(a, b, s=1):
    return [[x + s * y for x, y in zip(r, t)] for r, t in zip(a, b)]


def times(s, a):
    return [[s * x for x in r] for r in a]


def flip(a):
    return [list(r) for r in zip(*a)]


def comm(a, b):
    return add(mul(a, b), mul(b, a), -1)


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def vanishes(a):
    return not any(x for r in a for x in r)


def ring(n=4):
    """A particle on n sites: hopping, point masses and a correlator."""
    hop = [[F(int((i - j) % n in (1, n - 1))) for j in range(n)] for i in range(n)]
    mass = [unit(n, a, a) for a in range(n)]
    weight = {0: F(4), 1: F(2), n - 1: F(2)}
    corr = [[weight.get((a - b) % n, F(1)) for b in range(n)] for a in range(n)]
    return hop, mass, corr


def double_commutator(hop, mass, corr, coefficient):
    """The form of Eq. (2): coefficient * sum D(a,b) [M_a, [M_b, X]]."""
    def generator(x):
        out = zero(len(x))
        for a, ma in enumerate(mass):
            for b, mb in enumerate(mass):
                out = add(out, times(coefficient * corr[a][b], comm(ma, comm(mb, x))))
        return out, comm(hop, x)
    return generator


def grw(n=5, bell=None):
    """Jumps K_x = diag(bell(x - q)) on a ring, with the squares summing to one."""
    bell = bell or {0: F(7, 9), 1: F(4, 9), n - 1: F(4, 9)}
    hop = [[F(int((i - j) % n in (1, n - 1))) for j in range(n)] for i in range(n)]
    jumps = [[[bell.get((x - q) % n, F(0)) if q == r else F(0) for r in range(n)] for q in range(n)]
             for x in range(n)]

    def generator(x):
        out = times(-1, x)
        for k in jumps:
            out = add(out, mul(mul(k, x), k))
        return out, comm(hop, x)
    return generator


def ladder(n, a, b, base=F(1, 2)):
    """Eqs. (25)-(26) on momenta -n..n with k = a/b.

    A kick from p to p' has amplitude base**(((b+a)p' - (b-a)p)**2),
    which is exp(-(r^2/2 hbar^2) |(1+k)Q + 2kp|^2) with Q = p' - p.
    """
    size = 2 * n + 1
    jumps = []
    for kick in range(-2 * n, 2 * n + 1):
        jump = zero(size)
        for p in range(-n, n + 1):
            if -n <= p + kick <= n:
                jump[p + kick + n][p + n] = base ** (((b + a) * (p + kick) - (b - a) * p) ** 2)
        jumps.append(jump)
    energy = [[F((i - n) ** 2) if i == j else F(0) for j in range(size)] for i in range(size)]

    def generator(x):
        out = zero(size)
        for jump in jumps:
            rate = mul(flip(jump), jump)
            out = add(out, mul(mul(jump, x), flip(jump)))
            out = add(out, times(F(1, 2), add(mul(rate, x), mul(x, rate))), -1)
        return out, comm(energy, x)
    return generator


def gibbs(n, a, b, base=F(1, 2), power=8):
    """Weights base**(8ab p^2), which is exp(-4k r^2 p^2 / hbar^2)."""
    return [[base ** (power * a * b * (i - n) ** 2) if i == j else F(0) for j in range(2 * n + 1)]
            for i in range(2 * n + 1)]


def fixes(generator, x):
    part, hamiltonian = generator(x)
    return vanishes(part) and vanishes(hamiltonian)


def csl_keeps_identity(build=double_commutator):
    hop, mass, corr = ring()
    smeared = [[[F(2 * (q == a) + ((q - a) % 4 in (1, 3))) if q == r else F(0) for r in range(4)]
                for q in range(4)] for a in range(4)]
    crossed = [add(m, hop) for m in mass]
    for family in (mass, smeared, crossed):
        for coefficient in (F(1), F(-1, 2), F(7, 3)):
            if not fixes(build(hop, family, corr, coefficient), eye(4)):
                raise ValueError("The double commutator must send the identity to zero")
    # The equation is not empty: with minus one half a coherence decays.
    probe = add(unit(4, 0, 1), unit(4, 1, 0))
    part, _ = build(hop, mass, corr, F(-1, 2))(probe)
    if part != times(-2, probe):
        raise ValueError("Coherence between two sites must decay at the stated rate")


def ito_average(printed=F(1)):
    """E[d(psi psi*)] from Eq. (1) is -1/2 sum D [M,[M,rho]]; Eq. (2) prints +1."""
    hop, mass, corr = ring()
    shift = [F(1), F(-2), F(3), F(0)]
    centred = [add(m, times(s, eye(4)), -1) for m, s in zip(mass, shift)]
    exact = double_commutator(hop, mass, corr, F(-1, 2))
    for i in range(4):
        for j in range(4):
            rho = add(unit(4, i, j), unit(4, j, i))
            drift = zero(4)
            for a, ka in enumerate(centred):
                for b, kb in enumerate(centred):
                    term = add(mul(mul(ka, rho), kb),
                               times(F(1, 2), add(mul(mul(ka, kb), rho), mul(rho, mul(kb, ka)))), -1)
                    drift = add(drift, times(corr[a][b], term))
            if drift != exact(rho)[0]:
                raise ValueError("The average of Eq. (1) must carry minus one half")
    probe = add(unit(4, 0, 1), unit(4, 1, 0))
    if printed == F(-1, 2) or double_commutator(hop, mass, corr, printed)(probe)[0] != times(4, probe):
        raise ValueError("The printed coefficient must differ from the derived one")


def grw_keeps_identity(bell=None):
    generator = grw(bell=bell)
    if not fixes(generator, eye(5)):
        raise ValueError("The averaged jump must fix the identity")
    probe = add(unit(5, 0, 1), unit(5, 1, 0))
    if generator(probe)[0] != times(F(56, 81) - 1, probe):
        raise ValueError("Coherence between neighbours must decay")


def dissipative_moves_identity(cases=((2, 1, 3), (2, 1, 2), (3, 1, 3), (2, 2, 5))):
    for n, a, b in cases:
        if not fixes(ladder(n, 0, b), eye(2 * n + 1)):
            raise ValueError("Without dissipation the ladder must fix the identity")
        generator = ladder(n, a, b)
        part, hamiltonian = generator(eye(2 * n + 1))
        diagonal = [part[i][i] for i in range(2 * n + 1)]
        if not vanishes(hamiltonian) or part != [[d if i == j else F(0) for j in range(2 * n + 1)]
                                                 for i, d in enumerate(diagonal)]:
            raise ValueError("The image of the identity must be diagonal")
        if vanishes(part) or sum(diagonal) != 0:
            raise ValueError("The dissipative equation must move the identity and keep the trace")
        if not (diagonal[n] > 0 > diagonal[0] and diagonal[0] == diagonal[-1]):
            raise ValueError("Weight must flow from the highest momenta to the lowest")
        if not sum((i - n) ** 2 * d for i, d in enumerate(diagonal)) < 0:
            raise ValueError("The even mixture must lose energy")
        probe = add(unit(2 * n + 1, 0, 1), unit(2 * n + 1, 1, 2))
        if trace(generator(probe)[0]) != 0:
            raise ValueError("The generator must keep the trace")
    # The continuum ratio of inflow to outflow, one dimension, by summation.
    for k in (0.0, 1 / 3, 0.5, 0.9):
        for p in (0.0, 0.7, -2.3):
            def flow(scale):
                return sum(0.02 * math.exp(-(scale * 0.02 * q + 2 * k * p) ** 2) for q in range(-40000, 40001))
            if abs(flow(1 - k) / flow(1 + k) - (1 + k) / (1 - k)) > 1e-9:
                raise ValueError("Inflow over outflow must be (1+k)/(1-k) in each direction")
    # (1+k)Q + 2k(P-Q) = (1-k)Q + 2kP, the filter seen from the other side.
    grid = [F(-3, 2), F(-1, 3), F(0), F(2, 5), F(7, 4)]
    for k in grid:
        for q in grid:
            for p in grid:
                if (1 + k) * q + 2 * k * (p - q) != (1 - k) * q + 2 * k * p:
                    raise ValueError("Conjugated filter differs")
    # gamma m^2/((2 pi hbar)^3 m0^2) * (pi hbar^2/r^2)^(3/2) = lambda m^2/m0^2, squared, with pi a symbol.
    for pi in (F(3), F(22, 7)):
        for hbar, r in ((F(2), F(5)), (F(1, 3), F(7, 2))):
            if (F(1) / (2 * pi * hbar) ** 3) ** 2 * (pi * hbar ** 2 / r ** 2) ** 3 != F(1) / (4 * pi * r ** 2) ** 3:
                raise ValueError("Prefactor differs")


def thermal_point(cases=((2, 1, 3), (2, 1, 2), (3, 1, 3), (2, 2, 5)), power=8):
    for n, a, b in cases:
        for base in (F(1, 2), F(4, 5)):
            generator = ladder(n, a, b, base)
            weights = gibbs(n, a, b, base, power)
            if not fixes(generator, weights):
                raise ValueError("The thermal weights must be stationary")
            if weights[0][0] == weights[n][n]:
                raise ValueError("The thermal weights must differ from the even mixture")
            total = trace(weights)
            size = 2 * n + 1
            part, _ = generator(eye(size))
            drift = sum((F(1, size) - weights[i][i] / total) * part[i][i] / size * total / weights[i][i]
                        for i in range(size))
            if not drift < 0:
                raise ValueError("The even mixture must approach the thermal weights")
    # Detailed balance as an identity of polynomials, on a grid that decides degree two.
    grid = [F(-3, 2), F(-1, 3), F(0), F(2, 5), F(7, 4)]
    for k in grid:
        for p in grid:
            for q in grid:
                left = ((1 + k) * q - (1 - k) * p) ** 2 + 4 * k * p ** 2
                right = ((1 + k) * p - (1 - k) * q) ** 2 + 4 * k * q ** 2
                if left != right:
                    raise ValueError("Detailed balance fails")
    # The alternative filter (A2): forward minus backward exponent is 4k(|P+Q|^2 - |P|^2).
    for k in grid:
        for q in (F(1, 2), F(3), F(5, 7)):
            for s in grid:
                forward = ((1 + k) * q + 2 * k * s / q) ** 2
                backward = ((1 - k) * q - 2 * k * s / q) ** 2
                if forward - backward != 4 * k * (q * q + 2 * s):
                    raise ValueError("Detailed balance fails for the alternative filter")
    # 1/(2 m kT) = 4 k r^2/hbar^2 with k = hbar/(2 m v r) gives kT = hbar v/(4 r).
    for hbar, m, v, r in ((F(2), F(3), F(5), F(7)), (F(1, 3), F(5, 2), F(4), F(1, 9))):
        k = hbar / (2 * m * v * r)
        heat = hbar ** 2 / (8 * k * m * r ** 2)
        if heat != hbar * v / (4 * r) or F(3, 2) * heat != 3 * hbar ** 2 / (16 * k * m * r ** 2):
            raise ValueError("Temperature differs from Eqs. (31) and (32)")


def xenon_arithmetic(limit90=F(30, 10000), limit95=F(37, 10000)):
    """Limits on lambda/r_C^2 in 1/(s m^2) against the proposed values."""
    length = F(1, 10 ** 7)
    pair = F(1, 10 ** 16) / length ** 2
    if pair != F(1, 100) or not pair > limit95 > limit90:
        raise ValueError("The pair of Ghirardi, Rimini and Weber must lie above both limits")
    rate = 1e-36 / (4 * math.pi * 1e-14) ** 1.5
    if abs(rate - 2.2e-17) > 0.1e-17:
        raise ValueError("The rate from the 1990 strength differs from the quoted 2.2e-17")
    quoted = F(22, 10 ** 18) / length ** 2
    if not quoted < limit90 < limit95 or not rate / 1e-14 < float(limit90):
        raise ValueError("The quoted CSL rate must lie below both limits")
    if not limit90 * length ** 2 == F(3, 10 ** 17):
        raise ValueError("The limit on the rate at 1e-7 m differs")


def same_average_different_outcomes():
    """Two outcome rules with one average: no function of the average tells them apart."""
    first = [[[F(2), F(0)], [F(0), F(1)]], [[F(1), F(0)], [F(0), F(2)]]]
    first = [times(F(1), k) for k in first]
    turn = [[F(3, 5), F(4, 5)], [F(-4, 5), F(3, 5)]]
    second = [add(times(turn[i][0], first[0]), times(turn[i][1], first[1])) for i in range(2)]
    for i in range(2):
        for j in range(2):
            rho = add(unit(2, i, j), unit(2, j, i))
            images = [add(mul(mul(rule[0], rho), flip(rule[0])), mul(mul(rule[1], rho), flip(rule[1])))
                      for rule in (first, second)]
            if images[0] != images[1]:
                raise ValueError("The two rules must share their average")
    half = times(F(1, 2), eye(2))
    outcomes = [[times(F(1, 5), mul(mul(k, half), flip(k))) for k in rule] for rule in (first, second)]
    if outcomes[0][0] != [[F(4, 10), F(0)], [F(0), F(1, 10)]] or outcomes[0] == outcomes[1]:
        raise ValueError("The single outcomes must differ")
    if add(outcomes[0][0], outcomes[0][1]) != half:
        raise ValueError("The Chapter 20 weights must average to the even mixture")


def remark_examples():
    window = range(-6, 7)
    two_sided = {n: n + 1 for n in window}
    if any(sum(1 for n in window if two_sided[n] == m) != 1 for m in range(-5, 7)):
        raise ValueError("Each place of the two-sided shift has one source")
    if any(two_sided[n] < 1 for n in window if n >= 1) or two_sided[0] != 1:
        raise ValueError("The two-sided shift must keep YES and enter it from zero")
    one_sided = {n: n + 1 for n in range(12)}
    sources = [sum(1 for n in one_sided if one_sided[n] == m) for m in range(12)]
    if sources != [0] + [1] * 11 or len(set(one_sided.values())) != len(one_sided):
        raise ValueError("The one-sided shift is one-to-one and leaves place zero without a source")
    # Reset on two levels: YES is the lower level. It is entered, and the identity is not kept.
    def reset(x):
        return times(trace(x), unit(2, 0, 0))
    if reset(unit(2, 1, 1)) != unit(2, 0, 0) or reset(eye(2)) == eye(2):
        raise ValueError("The reset must enter YES and change the identity")
    for carrier in range(1, 5):
        for outside in range(1, 5):
            if len({(c, o) for c in range(carrier) for o in range(outside)}) != carrier * outside:
                raise ValueError("Two finite factors give a finite product")


CHECKS = {
    "csl_keeps_identity": csl_keeps_identity,
    "ito_average": ito_average,
    "grw_keeps_identity": grw_keeps_identity,
    "dissipative_moves_identity": dissipative_moves_identity,
    "thermal_point": thermal_point,
    "xenon_arithmetic": xenon_arithmetic,
    "same_average_different_outcomes": same_average_different_outcomes,
    "remark_examples": remark_examples,
}


def cases():
    for check in CHECKS.values():
        check()


def record():
    return json.loads((HERE / "passages.json").read_text(encoding="utf8"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--online", action="store_true", help="fetch the arXiv sources again")
    args = parser.parse_args()
    data = validate(record())
    if args.online:
        refetch(data)
    cases()
    for key, waiting in status(data).items():
        if waiting:
            print(f"{key}: the review stands for the corrected text; open corrections {', '.join(waiting)}")
        else:
            print(key)


if __name__ == "__main__":
    main()
