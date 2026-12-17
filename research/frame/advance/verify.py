"""Review the sealed dephasing comparison against versioned source lines.

Use --online to refetch the files and --lean to compile Kept.lean."""
import argparse
from hashlib import sha256
import json
from math import log, sqrt
import os
from pathlib import Path
from subprocess import PIPE, check_output, run
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]

# A key is page:line in the output of `pdftotext -layout` on the fetched file.
# Pages count form feeds and lines count lines of the whole output, both from
# one. Only the fragments needed to identify each statement are kept here.
PAPERS = {
    "bgh": ("1301.1995v1", {
        "1:7": "arXiv:1301.1995v1 [quant-ph] 9 Jan 2013",
        "2:70": "impossible even to store a single (unknown) qubit",
        "4:166": "gates are perfect",
        "4:168": "no memory or correlation",
        "4:174": "single-qubit and two-qubit gates in parallel",
        "4:176": "arbitrary many-qubit unitaries",
        "4:178": "only control available to us is via unitary gates",
        "5:230": "(1 − p)ρ + pZρZ",
        "6:273": "Consider a dephasing channel",
        "6:275": "There exists a constant pT",
        "6:284": "set aside begin in the state",
        "6:293": "Begin with an EPR pair",
        "6:294": "other qubit stored in a noisy quantum computer",
        "6:296": "For any p > 0",
        "6:298": "quantum circuit applied to the noisy system",
        "6:299": "from a separable state with the reference system",
        "6:302": "recovered (with high",
        "7:332": "since the entropy is bounded by n",
        "8:382": "A perfect decoding map",
        "8:385": "which is necessarily far",
        "13:642": "gap between the upper and lower bounds",
        "13:643": "O(n/ log n) time using a good QECC",
        "13:644": "Can this upper bound be improved",
        "13:645": "better than the obvious one"}),
    "pastawski": ("0904.4861v2", {
        "1:14": "arXiv:0904.4861v2 [quant-ph] 21 Sep 2009",
        "1:12": "lifetime increases at most logarithmically",
        "4:234": "(such as dephas",
        "4:235": "allows for storage of ancillas, potentially yielding",
        "4:236": "a linear survival time"}),
    "subdivision": ("1310.2856v2", {
        "1:21": "arXiv:1310.2856v2 [quant-ph] 20 Mar 2015",
        "2:108": "memory of fixed size have been studied in [13]",
        "11:929": "Upper bound for depolarizing Liouvillians",
        "13:1140": "Lower bound with pure fixed points",
        "14:1154": "for any Liouvillian L with a pure fixed point"}),
    "production": ("1505.04678v2", {
        "1:6": "arXiv:1505.04678v2 [quant-ph] 19 May 2015",
        "18:1191": "Upper bound for doubly stochastic, primitive Liouvillians",
        "18:1208": "similar in flavor to results by Ben-Or"}),
    "overhead": ("2202.00119v2", {
        "1:13": "arXiv:2202.00119v2 [quant-ph] 14 Mar 2024",
        "4:188": "Theorem 1. Let I denote the qubit identity channel",
        "4:219": "for more than an exponential",
        "5:250": "impossible to store quantum information for more than a",
        "5:251": "polynomial number of time steps, however again assuming no fresh ancilla"}),
    "reservoir": ("2610.26228v1", {
        "1:15": "arXiv:2610.26228v1 [quant-ph] 19 Oct 2026",
        "24:1667": "dephasing a polynomial time",
        "24:1670": "survives pure dephasing forever"}),
    "clifford": ("2510.08451v1", {
        "1:7": "arXiv:2510.08451v1 [quant-ph] 9 Oct 2025",
        "1:13": "Clifford circuits under interspersed depolarizing noise"}),
    "undecidable": ("2611.29134v1", {
        "1:10": "arXiv:2611.29134v1 [quant-ph] 22 Nov 2026",
        "1:20": "with depolarizing noise on every",
        "10:537": "under depolarization without fresh resources"}),
    "bath": ("2609.18267v1", {
        "1:8": "arXiv:2609.18267v1 [quant-ph] 16 Sep 2026",
        "1:16": "no reset, discard, fresh ancilla or uncounted controller",
        "12:627": "Proposition 7.2 (qubit dephasing)"}),
    "transference": ("1904.11043v2", {
        "1:16": "arXiv:1904.11043v2 [quant-ph] 4 Jun 2021",
        "12:883": "The dephasing QMS"}),
}
# Fetched and searched for five words. None states a storage time for this model.
SCREENED = ("2007.13506v2", "1807.08838v1", "1803.05379v3", "1504.06143v2", "1804.10100v2",
            "2610.00242v1", "2306.02836v2", "2403.13927v3", "2609.33508v1", "2510.19928v3",
            "2412.19803v3", "2503.17243v1", "1310.2984v3", "2003.01885v2", "2009.05532v1",
            "2110.10638v2", "2112.00716v3", "2205.13454v3", "2306.15531v2", "2306.16659v1",
            "2411.12805v2", "2503.22823v3", "2504.10247v2", "2507.02043v2", "2606.17729v3")
WORDS = ("dephas", "fresh", "ancilla", "quantum memory", "storage")
INDICES = ("semantic_scholar", "inspire", "openalex", "arxiv_abstract_page", "arxiv_ids_listed")
REFUSED = ("scholar.google.com", "dblp.org", "api.semanticscholar.org")

# The statements of this repository that the scope table reads. A fragment
# must occur in the file. Line numbers are left out so that unrelated edits
# to these files leave the check alone.
LOCAL = {
    "research/frame/Lifetime.lean": (
        "(hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2) (dp : 0 < δ) (target : δ < 1/2)",
        "∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →",
        "(∃ t : ℕ, c * n / log n ≤ t ∧",
        "(∀ j, (Φ j).IsUnitary) ∧ (∀ j, (Φ j).map 1 = 1) ∧",
        "(Λ : CPTPMap (Fin n → Bool) (Fin 1 → Bool)), (∀ j, (Φ j).map 1 = 1) →",
        "(t:ℝ) ≤ C*n/log n :=",
        "'Lifetime.sealed' depends on axioms: [propext, Classical.choice, Quot.sound]"),
    "monograph/checks/lean/ThieleBook/SealedMemory.lean": (
        "| i :: is => phase p (fun a => a i) ∘ₘ boxNoise p is",
        "Φ j ∘ₘ boxNoise p (List.finRange n)",
        "| j+1 => ((CPTPMap.id (dIn := Fin k → Bool)).prod (tick p Φ j)) (run p Φ ρ₀ j)",
        "vec z := if z.1 = z.2 then (((Real.sqrt (Fintype.card R))⁻¹ : ℝ) : ℂ) else 0"),
    "monograph/checks/lean/ThieleBook/MemoryChannels.lean": (
        "(if b i=b j then 1 else ((1-2*(p:ℝ):ℝ):ℂ)) * ρ.m i j",),
    "monograph/checks/lean/ThieleBook/MemoryReadings.lean": (
        "mats b := if b then (MState.pure ψ).M else 1 - (MState.pure ψ).M",),
    "research/frame/PairTest.lean": (
        "def mass (j : ℕ) := (pt (run p Φ ρ j))⁻.trace",
        "theorem stays {δ : ℝ} {j t : ℕ} (before : j ≤ t)"),
    "research/frame/Joined.lean": (
        "def B (δ K : ℝ) := 8*(4/δ)*K/δ",
        "def A (δ K : ℝ) := δ/2 * exp (-(B δ K+4/δ)*log 2)",
        "def slope (p : Prob) (δ K : ℝ) := B δ K / (1-(1-2*(p:ℝ))^2) * log 2",
        "have lower : δ ≤ (pt x)⁻.trace := stays p Φ (start enc) Λ before.le endtest",
        "(hn : 1 < (n:ℝ)) (large : -4*log (2*A δ K) ≤ log n)"),
    "research/frame/Uniform.lean": (
        "def s (p : Prob) := (1 + (1-2*(p:ℝ)))/2",
        "def g (p : Prob) := 1-(1-2*(p:ℝ))^2/(s p)^2",
        "def K (p : Prob) := (4*(s p)^2+(s p-Real.log (1-s p)))/g p"),
    "research/frame/Attain.lean": (
        "∃ L : Layout l (u*(l-1)+h) u h, start odd L = fun _ => false",
        "(room : 1 + t*(l-1) ≤ n) :",
        "refine ⟨(2*rate p)⁻¹, by positivity, N, ?_⟩"),
    "research/frame/Majority.lean": (
        "def rate (p : ℝ) := 2/(-log (base p)) + 3",),
    "research/frame/advance/Kept.lean": (
        "δ ≤ mass p Φ (start enc) t → (t:ℝ) ≤ C*n/log n := by",
        "exact h n big t enc Φ ok (keep.trans (local_loss Λ _))",
        "'Kept.sealed' depends on axioms: [propext, Classical.choice, Quot.sound]"),
    "research/papers/sealed_dephasing.tex": (
        r"(1-a)T(1-h_2(F))\le a(n+1).",),
}
# What the write-up has to keep saying while the record stays as it is.
README = ("December 17, 2026", "1301.1995v1", "p. 13", "0904.4861v2", "2202.00119v2", "2610.26228v1",
          "A search can document what it found", "scholar.google.com", "dblp.org",
          "No obligation is discharged by this note")


def link(version):
    return f"https://arxiv.org/pdf/{version}"


def lines(text):
    """page:line -> the line with runs of white space collapsed."""
    out, n = {}, 0
    for page, chunk in enumerate(text.split("\f"), 1):
        for row in chunk.split("\n"):
            n += 1
            out[f"{page}:{n}"] = " ".join(row.split())
        n -= 1
    return out


def snapshot(name, raw, text):
    version, required = PAPERS[name]
    rows = lines(text)
    kept = {}
    for key, fragment in required.items():
        if fragment not in rows.get(key, ""):
            raise ValueError(f"{name} {key} lacks {fragment}")
        kept[key] = rows[key]
    return dict(link=link(version), version=version, sha256=sha256(raw).hexdigest(), statements=kept)


def digest(value):
    if len(bytes.fromhex(value)) != 32:
        raise ValueError("Not a SHA-256 digest")


def validate(data, online=False):
    if (set(data["papers"]) != PAPERS.keys() or set(data["screened"]) != set(SCREENED)
            or set(data["indices"]) != set(INDICES) or set(data["refused"]) != set(REFUSED)):
        raise ValueError("Incomplete source inventory")
    if data["read"] != "2026-12-17":
        raise ValueError("The record is dated December 17, 2026")
    for name, (version, required) in PAPERS.items():
        item = data["papers"][name]
        digest(item["sha256"])
        if (item["link"] != link(version) or item["version"] != version
                or item["read"] != data["read"] or set(item["statements"]) != set(required)
                or any(fragment not in item["statements"][key] for key, fragment in required.items())):
            raise ValueError(f"Source evidence differs for {name}")
        if online:
            raw = check_output(["curl", "-sSL", "--fail", item["link"]])
            text = check_output(["pdftotext", "-layout", "-", "-"], input=raw).decode()
            fresh = snapshot(name, raw, text)
            if any(fresh[k] != item[k] for k in fresh):
                raise ValueError(f"Full text differs for {name}")
    for version in SCREENED:
        item = data["screened"][version]
        digest(item["sha256"])
        if (item["link"] != link(version) or set(item["words"]) != set(WORDS)
                or any(type(count) is not int or count < 0 for count in item["words"].values())):
            raise ValueError(f"Screening record differs for {version}")
    index = data["indices"]
    for name in INDICES[:4]:
        digest(index[name]["sha256"])
    # The three indices disagree on the count. Each lists the papers read here.
    counts = [index[name]["citing"] for name in INDICES[:3]]
    if min(counts) < 39 or index["arxiv_abstract_page"]["versions"] != 1:
        raise ValueError("Citation record differs")
    listed = {entry.split("v")[0] for entry in index["arxiv_ids_listed"]}
    cited = ("subdivision", "production", "overhead", "reservoir", "clifford", "undecidable")
    if any(PAPERS[name][0].split("v")[0] not in listed for name in cited):
        raise ValueError("A paper read as citing the question is absent from the indices")
    # Three papers came from other searches. The record must not present them as citing.
    if any(PAPERS[name][0].split("v")[0] in listed for name in ("pastawski", "bath", "transference")):
        raise ValueError("Revisit how the papers outside the citation lists were found")


def scope(root=ROOT):
    for path, fragments in LOCAL.items():
        text = (root / path).read_text()
        for fragment in fragments:
            if fragment not in text:
                raise ValueError(f"{path} lacks {fragment}")


def constants(p, delta):
    """Uniform.K, Joined.B, Joined.A, Joined.slope and Majority.rate in natural logarithms."""
    s = (1 + (1-2*p))/2
    g = 1 - (1-2*p)**2/s**2
    k = (4*s**2 + (s - log(1-s)))/g
    b = 8*(4/delta)*k/delta
    ln2a = log(delta) - (b + 4/delta)*log(2)
    ceiling = max(2.0, 8*b/(1-(1-2*p)**2)*log(2))
    floor = 1/(2*(2/(-log(2*sqrt(p*(1-p)))) + 3))
    return k, ceiling, floor, -4*ln2a/log(2)


def h2(f):
    return -(f*log(f) + (1-f)*log(1-f))/log(2)


def cases():
    # The cubic time of Theorem 5.2 and the explicit linear ceiling of the
    # earlier paper, both for every n. A state within eps of a separable one in
    # Hilbert-Schmidt norm passes the Bell test with chance at most 1/2 + eps,
    # so the two are compared at eps = delta.
    for p in (0.01, 0.1, 0.25, 0.4):
        a = (1-2*p)**2
        for delta in (0.05, 0.25, 0.4):
            for n in (1, 2, 10, 10**3, 10**6):
                cubic = log(2)*n**3/(8*p*(1-p)*delta**2)
                linear = a*(n+1)/((1-a)*(1-h2(0.5+delta)))
                # For small delta the ratio tends to n^3/(a(n+1)), so a single
                # qubit with a > 1/2 is the one place where the printed cubic
                # time is the smaller number.
                if n > 1 and not linear < cubic:
                    raise ValueError("The linear ceiling is below the cubic time from two qubits on")
                if n == 1 and delta == 0.05 and (cubic < linear) != (a > 0.5):
                    raise ValueError("One qubit at small delta")
    # The n/ln n ceiling is proved from a threshold N and with a constant C.
    k, ceiling, floor, start = constants(0.1, 0.4)
    if not (30 < k < 31 and 9e4 < ceiling < 1e5 and 0.07 < floor < 0.08 and 24000 < start < 25000):
        raise ValueError("Constants at p = 0.1, delta = 0.4")
    # It falls below the linear ceiling only once ln n exceeds this.
    a = 0.64
    if not 28000 < ceiling/(a/((1-a)*(1-h2(0.9)))) < 28500:
        raise ValueError("Crossing with the linear ceiling")
    # The constant is not uniform as the flip chance goes to zero, so the
    # statement has no continuous-time limit. It grows faster than 1/p.
    if not constants(0.001, 0.4)[1]*0.001 > 10*constants(0.01, 0.4)[1]*0.01:
        raise ValueError("Growth of the constant at small flip chance")
    # A perfect stored pair padded with n-1 uniform qubits is this close in
    # Hilbert-Schmidt norm to a product state. The norm is not monotone under
    # the partial trace a decoder performs.
    for n in (1, 9, 41):
        gap = sqrt(3/4)*2**(-(n-1)/2)
        if (gap < 1e-3) != (n == 41):
            raise ValueError("Hilbert-Schmidt gap")
    # Bell pair with amplitude damping gamma on the box half. Its partial
    # transpose has the eigenvalue (gamma - sqrt(gamma^2 + 4(1-gamma)))/4. With
    # sigma = diag(1/2 + gamma/4, 1/2 - gamma/4) the operator 1 (x) sigma - rho
    # is positive when gamma^2/16 >= (1-gamma)/4 and both remaining diagonal
    # entries are positive. Its own Bell overlap is (1 + sqrt(1-gamma))^2/4.
    gamma = 0.85
    negative = (gamma - sqrt(gamma**2 + 4*(1-gamma)))/4
    if not (abs(negative + 0.075) < 1e-12 and gamma**2/16 >= (1-gamma)/4
            and 0.5 + gamma/4 - gamma/2 > 0 and (1 + sqrt(1-gamma))**2/4 < 0.5):
        raise ValueError("Damped pair")
    # Below the stated range the certificate is unavailable.
    if 0.8**2/16 >= (1-0.8)/4:
        raise ValueError("Range of the damped pair")


def order(name, frame, found):
    """The research modules a file imports, each after its own imports."""
    for row in (frame / f"{name}.lean").read_text().splitlines():
        if row.startswith("import ") and (frame / f"{row.split()[1]}.lean").exists():
            order(row.split()[1], frame, found)
    if name not in found:
        found.append(name)
    return found


def lean(root=ROOT):
    """Compile the modules Kept.lean imports and then the file itself. The file
    guards its own assumption reports, so a clean run prints nothing."""
    frame = root / "research/frame"
    modules = order("advance/Kept", frame, [])
    with TemporaryDirectory(prefix="kept-proof-") as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        for module in modules:
            out = Path(tmp) / f"{Path(module).name}.olean"
            result = run(["lake", "env", "lean", "--root", str(frame), "-o", str(out),
                          str(frame / f"{module}.lean")],
                         cwd=root / "monograph/checks/lean", env=env, stdout=PIPE, text=True)
            if result.returncode or (module == modules[-1] and result.stdout):
                raise RuntimeError(f"Unexpected proof report for {module}:\n" + result.stdout)
    return modules


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--online", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    if args.lean:
        print(f"Kept.lean checked after {len(lean()) - 1} imported research modules.")
    data = json.loads((HERE / "sources.json").read_text())
    validate(data, args.online)
    scope()
    cases()
    text = (HERE / "README.md").read_text()
    for part in README:
        if part not in text:
            raise ValueError(f"Revisit the write-up: {part}")
    for name in data["papers"]:
        if PAPERS[name][0] not in text:
            raise ValueError(f"The write-up omits {PAPERS[name][0]}")
    print("Checked source lines, local statements and boundary examples for the sealed dephasing comparison.")


if __name__ == "__main__":
    main()
