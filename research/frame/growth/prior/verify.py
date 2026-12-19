"""Review the growth and reserve comparisons against versioned source lines.

Use --online to refetch every quoted file and compare digests and lines.
The exit status is 2 while any clause of the record is marked not verified."""
import argparse
from fractions import Fraction
from functools import lru_cache, reduce
from hashlib import sha256
from itertools import product
import json
from math import ceil, exp, gcd, lcm, log
from pathlib import Path
from subprocess import check_output
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
READ = "2026-12-17"

ARXIV = "https://arxiv.org/pdf/"
# name -> (link, version, lines). A key is page:line in the output of
# `pdftotext -layout` on the fetched file. Pages count form feeds and lines
# count lines of the whole output, both from one. Only the fragment needed to
# identify each statement is kept here. Two of the files are scans, so their
# fragments follow the text layer letter for letter, misreadings included.
PAPERS = {
    "bui": (ARXIV + "2104.13073v3", "2104.13073v3", {
        "1:13": "arXiv:2104.13073v3 [math.FA] 5 Sep 2022",
        "1:28": "nonnegative integer r and two positive numbers",
        "2:68": "finite sets of matrices in this text",
        "2:73": "the maximum norm will be used",
        "3:169": "there is an edge from i to j if and only if",
        "6:337": "Theorem 3. If λ > 0 then there exists a nonnegative integer r so that for every n",
        "6:339": "const nr λn ≤ kΣn k ≤ const nr λn",
        "6:367": "Let r be one less than the maximal number of components C in a chain with"}),
    "zijm": ("https://ir.cwi.nl/pub/32056/32056D.pdf", "Mathematisch Centrum, 1982", {
        "4:21": "vrijdag 29 januari 1982",
        "13:270": "Then K has the product property if",
        "13:307": "where the maximum is taken component-wise and x(O) denotes a fixed strictly",
        "36:1426": "The length of a chain is the number of basic",
        "37:1488": "is the length of its longest chain",
        "47:1956": "the index of P. It is",
        "65:2854": "THEOREM 3.6. Let K be a finite set of square nonnegative matrices with the",
        "65:2855": "product property. Let",
        "65:2865": "b. There exist a matrix PE K",
        "65:2866": "strictly positive vectors u(k), defined on D(k), such that",
        "65:2871": "is the union of all classes with",
        "65:2878": "c. Choose x(O)",
        "66:2885": "Then there exist constants",
        "66:2909": "heen proved by SLADKY"}),
    "sladky1": ("https://www.kybernetika.cz/content/1980/6/526/paper.pdf", "Kybernetika 16 (1980)", {
        "1:1": "V O L U M E 16 (1980), N U M B E R 6",
        "1:15": "obeys the dynamic programming recursion x(n",
        "1:37": "we suppose that the set F possesses",
        "7:269": "equals to the index of Q(f)",
        "7:275": "is the maximum number of such irreducible classes that can be",
        "11:465": "Theorem 3.2. In a finite number of policy improvement steps",
        "18:784": "Theorem 4.1. For given x(0)",
        "20:843": "Remark 4.4. Let",
        "20:849": "mentioned in the Introduction. Then the sequence",
        "21:911": "also showed the",
        "21:913": "proof of our Theorem 4.1",
        "22:937": "U. G. Rothblum: Algebraic Eigenspaces of Nonnegative Matrices"}),
    "bondarenko": (ARXIV + "math/0606047v2", "math/0606047v2", {
        "1:2": "arXiv:math/0606047v2 [math.OC] 13 Sep 2008",
        "1:19": "matrices A and B, possibly not in K, such that",
        "2:63": "He showed that there is a simultaneous block-triangular decomposition",
        "2:67": "obtained the same block-triangular",
        "2:84": "K is constructed by all possible interchanges of corresponding rows selected",
        "2:91": "there exists constant q > 0 such that an ≤ q · bn for",
        "3:106": "exist matrices B and C in K which give the lowest and the greatest asymptotic behavior",
        "6:286": "proved in [17, Theorem 3.1] that η(A) = ν(A)",
        "8:365": "Let k be the maximal among such numbers. Then",
        "11:538": "By similar arguments one can show that there exists C ∈ K such that",
        "20:993": "[16] U. G. Rothblum and P. Whittle. Growth optimality for branching",
        "20:1023": "[25] W. H. M. Zijm. Generalized eigenvectors and sets of nonnegative matrices"}),
    "games": (ARXIV + "1506.04885v3", "1506.04885v3", {
        "1:3": "arXiv:1506.04885v3 [cs.GT] 21 Dec 2015",
        "2:111": "Following [4], given N sets of M -dimensional rows",
        "3:153": "admit a simple characterization: as stated in [16, Theorem 2]",
        "3:155": "= max ρ(A),",
        "5:260": "is the growth rate of the",
        "9:447": "Theorem 13. Let A and E be compact IRU-sets of non-negative matrices",
        "9:448": "Adam and Eve possess constant optimal strategies",
        "10:518": "∃v > 0 ∀A ∈ A (Av < αv); (12)",
        "10:523": "If the matrices are only non-negative, the equivalences (12) above",
        "13:680": "[4] Vincent D. Blondel and Yurii Nesterov",
        "13:704": "[16] Yurii Nesterov and Vladimir Yu. Protasov. Optimizing the spectral radius"}),
    "jpb": (ARXIV + "cs/0604047v1", "cs/0604047v1", {
        "1:3": "arXiv:cs/0604047v1 [cs.CC] 11 Apr 2006",
        "3:129": "The function N (t) gives the largest number",
        "3:141": "there exist constants C1 , C2 , k, such that",
        "3:142": "rate of growth k is an integer such that 0 ≤ k ≤ n − 1",
        "12:551": "Theorem 3. For any finite set Σ of integer nonnegative matrices with",
        "15:662": "are not periodic, that is, the optimal asymptotic product is not"}),
    "varney": (ARXIV + "2209.00449v1", "2209.00449v1", {
        "1:4": "[math.OC] 1 Sep 2022",
        "1:21": "give the first example of a finite set whose marginal instability rate sequence",
        "19:1097": "1 sin θ cos θ − 1",
        "19:1098": "0 cos θ − sin θ",
        "19:1122": "and has marginal instability rate sequence (bn ) satisfying",
        "24:1496": "with a non-negative integer exponent strictly smaller than d"}),
    "language": (ARXIV + "0711.4990v1", "0711.4990v1", {
        "1:4": "arXiv:0711.4990v1 [cs.DM] 30 Nov 2007",
        "1:21": "accepts a language of polynomial or exponential growth",
        "1:23": "the order of polynomial growth in quadratic time"}),
    "bjorner": ("https://link.springer.com/content/pdf/10.1023/A:1022467132614.pdf",
                "J. Algebraic Combin. 1 (1992)", {
        "1:1": "Journal of Algebraic Combinatorics 1 (1992), 305-328",
        "3:112": "we let D = max",
        "13:551": "period vector for G if it is non-negative, integral, and Lv = 0",
        "13:555": "vector is primitive if its entries have no non-trivial common divisor",
        "13:558": "PROPOSITION 4.1. (i) Every strongly connected digraph G has a unique primitive",
        "13:561": "(ii) If G is connected eulerian",
        "13:566": "the period length per(G) of the strongly connected digraph G",
        "13:570": "It follows from Lemma 3.2 that for the stationary distribution q",
        "17:734": "length and period length are exponentially large",
        "17:736": "per(G) can be exponentially large",
        "17:750": "u has magnitude less than",
        "22:984": "2, and d+(ui) = 3 for all i"}),
    "coeulerian": (ARXIV + "1502.04690v3", "1502.04690v3", {
        "1:2": "arXiv:1502.04690v3 [math.CO] 11 Sep 2015",
        "1:29": "where κ(v) is the number of spanning trees of G oriented toward v",
        "1:37": "∆f (v) = dv f (v) −",
        "3:116": "edge multiplicities 2 to the right and 3 to the left",
        "4:141": "the values π(v) may be exponentially large. Figure 1 shows a coEulerian graph on",
        "6:259": "Lemma 2.7. [5, Prop. 4.1] A strongly connected multigraph G has a unique primitive",
        "7:268": "Lemma 2.8 ([1, 9]). ∆κ = 0.",
        "7:272": "the unique primitive period vector of G.",
        "7:288": "ord(γs ) = κ(s)/M"}),
    "skomra": (ARXIV + "2109.04976v1", "2109.04976v1", {
        "1:8": "arXiv:2109.04976v1 [math.CO] 10 Sep 2021",
        "2:88": "tree formula [11, Lemma 3.2], to obtain optimized bounds",
        "3:134": "common denominator is not greater than min{nD, nM n−1 }.",
        "9:489": "has no outgoing edges and every other vertex has exactly one outgoing edge",
        "9:501": "Proposition 3.2. For every n ⩾ 2 we have",
        "9:505": "M →+∞ nM",
        "10:515": "sequence of prime numbers",
        "10:548": "bound of Theorem 1.1 remains optimal even if one only wants to bound the"}),
    "aksoy": (ARXIV + "1602.01162v1", "1602.01162v1", {
        "1:3": "arXiv:1602.01162v1 [math.CO] 3 Feb 2016",
        "1:13": "we focus on the principal ratio, which is the ratio of maximum to minimum",
        "1:33": "its principal ratio can be exponentially large in n",
        "2:84": "γ(D) ≤ k d ,",
        "2:86": "where d is the diameter of the graph and k is the maximum out-degree",
        "4:175": "Since regular directed graphs are Eulerian with out-degrees all equal, they achieve",
        "4:200": "Theorem 1. The maximum of the principal ratio of the stationary distribution over all",
        "4:204": "+ o(1) (n − 1)!."}),
    "gusev": ("https://drops.dagstuhl.de/storage/00lipics/lipics-vol058-mfcs2016/"
              "LIPIcs.MFCS.2016.48/LIPIcs.MFCS.2016.48.pdf", "LIPIcs.MFCS.2016.48", {
        "1:37": "Digital Object Identifier 10.4230/LIPIcs.MFCS.2016.48",
        "3:138": "adjacency matrix A(G) of a primitive k-out-regular digraph G",
        "3:142": "distribution of the Markov chain associated with G by assigning the probability",
        "3:145": "demonstrated by Friedman [11]",
        "4:207": "is the least common multiple of the denominators of entries of",
        "11:622": "Theorem 16. Let w be the sum of the coordinates of the integer eigenvector",
        "11:625": "the reset threshold of A is at most 1 + (n − 1)(w − 2)"}),
    "pham": (ARXIV + "1403.5875v8", "1403.5875v8", {
        "1:3": "arXiv:1403.5875v8 [math.CO] 30 Jun 2015",
        "1:18": "on a strongly connected digraph the stationary distribution of the simple"}),
    # Read on December 19, 2026 (LATER below).
    "bn09": ("https://perso.uclouvain.be/vincent.blondel/publications/09BN.pdf",
             "SIAM J. Matrix Anal. Appl. 31 (2009) 865-876, published text", {
        "1:18": "also given by the largest spectral radius of the matrices in the set",
        "1:72": "Copyright © by SIAM",
        "2:103": "the JRR coincides with the JSR and with the",
        "2:104": "largest spectral radius of the matrices in the set",
        "4:256": "the above discussion also applies to the JRR",
        "8:492": "Theorem 2. For a set M satisfying condition (3.1), we have",
        "8:494": "(3.2) max ρ(A) = ρ(M) = σ(M).",
        "8:501": "(3.3) max ρ(A) = ρ(M) = σ(M) = ρ(A∗ )."}),
    "jpb08": ("https://perso.uclouvain.be/vincent.blondel/publications/08JPB.pdf",
              "Linear Algebra Appl. 428 (2008) 2296-2311, published text", {
        "1:14": "Received 11 April 2006; accepted 1 August 2007",
        "3:134": "such that C1 t k ⩽ Ft",
        "3:135": "rate of growth k is an integer such that 0 ⩽ k ⩽ n − 1",
        "10:471": "Theorem 3. For any finite set",
        "11:481": "⩽ C2 t k (4)",
        "11:497": "In particular, k ⩽ n − 1."}),
    "kari": ("https://perso.ens-lyon.fr/eric.thierry/Graphes2010/roadcoloring-kari.pdf",
             "Theoret. Comput. Sci. 295 (2003) 223-232, published text", {
        "1:30": "admissible (k-admissible, to be precise) if all",
        "3:112": "originally presented in the Friedman paper [6]",
        "4:162": "has a positive left eigenvector e",
        "4:163": "chosen with relatively prime integer components",
        "4:168": "Example 1. Consider the non-Eulerian digraph in Fig. 1",
        "4:169": "the weight times k equals"}),
    "chung": ("https://math.ucdavis.edu/~saito/data/digraphs/fanchung-lapdigraphs.pdf",
              "Ann. Comb. 9 (2005) 1-19, published text", {
        "1:1": "Annals of Combinatorics 9 (2005) 1-19",
        "3:125": "all equal, we have φ = 1/n.",
        "3:132": "Example 2.4. We consider a directed graph on n vertices",
        "3:137": "the Perron vector φ of G satisfies",
        "11:574": "can be exponentially small"}),
    "friedman_pre": ("https://www.cs.ubc.ca/~jf/pubs/web_stuff/roadmap.pdf",
                     "author's preprint, last modified January 26, 1989", {
        "1:4": "Last modified: Jan 26, 1989",
        "1:17": "has a positive left eigenvector",
        "1:19": "components are integers with no common factor",
        "1:21": "call w(v) the weight of v",
        "2:53": "G has indegree 2 everywhere then W = |V |"}),
    # Supplied by the owner on December 19, 2026 as files from these addresses.
    "eriksson": ("https://www.ams.org/proc/1991-112-04/S0002-9939-1991-1065944-3/S0002-9939-1991-1065944-3.pdf",
                 "Proc. Amer. Math. Soc. 112 (1991) 1203-1205, published text", {
        "1:3": "Volume 112, Number 4, August 1991",
        "1:17": "This paper demonstrates a game with",
        "1:38": "Take a bidirected circuit of",
        "1:45": "Received by the editors July 29, 1989.",
        "3:111": "clearly showing that the growth is exponential."}),
    "zijm84": ("https://www.sciencedirect.com/science/article/pii/0024379584901617/pdf",
               "Linear Algebra Appl. 59 (1984) 91-113, published text", {
        "1:1": "Generalized Eigenvectors and Sets of Nonnegative Matrices",
        "1:24": "interchanges of corresponding rows",
        "1:25": "A simultaneous block-triangular decomposition",
        "9:412": "the index q(P) is equal to its degree v(P)",
        "17:839": "is at least polynomially bounded in",
        "17:841": "possible to give a precise polynomial expansion of x(n)",
        "17:843": "(compare also [18])",
        "23:1131": "Zijm, Asymptotic expansions of dynamic programming recursions with"}),
    "rothblum75": ("https://www.sciencedirect.com/science/article/pii/0024379575900506/pdf",
                   "Linear Algebra Appl. 12 (1975) 281-292, published text", {
        "2:49": "Algebraic Eigenspaces of Nonnegative Matrices",
        "2:96": "12, 281-292 (1975)",
        "3:140": "A chain of classes is a collection of",
        "4:149": "The length of a chain is the number",
        "4:190": "THEOREM 3.1. Let P be a square nonnegative matrix having spectral",
        "5:205": "(2) The index of P equals the length of its longest chain."}),
    "friedman90": ("https://doi.org/10.2307/2047767",
                   "Proc. Amer. Math. Soc. 110 (1990) 1133-1135, published text, from page images", {
        "1:13": "Volume 110, Number 4, December 1990",
        "1:58": "Received by the editors December 15, 1986",
        "2:82": "has a positive left eigenvector",
        "2:84": "ponents are integers with no common factor",
        "2:86": "has indegree 2 everywhere, then W = |V|",
        "2:100": "Theorem 2.1. There exist i and subsets",
        "3:170": "Corollary 3.3. If W is a prime power"}),
}
# Papers of PAPERS read after the record's date, with the day each was read.
LATER = dict.fromkeys(("bn09", "jpb08", "kari", "chung", "friedman_pre", "eriksson", "zijm84",
                       "rothblum75", "friedman90"), "2026-12-19")
# Fetched and searched for five words. None is relied on for a verdict.
SCREENED = {
    "sladky2": "https://www.kybernetika.cz/content/1981/4/310/paper.pdf",
    "bondarenko_v1": ARXIV + "math/0606047v1",
    "holroyd": ARXIV + "0801.3306v4",
    "rout": ARXIV + "1504.06840v1",
    "berlinkov": ARXIV + "1203.3402v1",
    "protasov": ARXIV + "1411.0497v1",
    "operator": ARXIV + "1904.05151v1",
    "trees": ARXIV + "2307.01962v1",
}
WORDS = ("round", "ceil", "period vector", "primitive", "exponential")
# The sources whose verdicts are compared with a rounded recursion. Each count
# is of the letters "round" and "ceil" anywhere in the extracted text.
ROUNDING = ("bui", "zijm", "sladky1", "bondarenko", "games", "jpb", "varney", "language")
REFUSED = ("epubs.siam.org", "pubsonline.informs.org", "www.ams.org", "doi.org",
           "linkinghub.elsevier.com", "web.cs.elte.hu", "dml.cz", "api.crossref.org",
           "ideas.repec.org", "www.sciencedirect.com", "research.dial.uclouvain.be",
           "fanchung.ucsd.edu", "research.tue.nl")
# Named by a source that was read, or by a note in this repository, and not read here.
UNREAD = ("nesterov_protasov_2013", "rothblum_whittle_1982", "published_versions")
SEARCHES = 34

OBLIGATIONS = ("DESK-GROWTH", "DESK-RESERVE")
ASPECTS = ("model", "hypotheses", "quantity", "constants", "range")
VERDICTS = ("already known", "follows directly from a known result", "differs in a named way", "not found")
STATUS = ("verified", "not verified")
CLAUSES = {
    "growth-operator": "DESK-GROWTH", "growth-starts": "DESK-GROWTH", "growth-rounding": "DESK-GROWTH",
    "growth-base": "DESK-GROWTH", "growth-order-above-one": "DESK-GROWTH",
    "growth-order-at-one": "DESK-GROWTH", "growth-one-table": "DESK-GROWTH",
    "growth-degree-rule": "DESK-GROWTH", "growth-threshold": "DESK-GROWTH",
    "growth-times": "DESK-GROWTH", "growth-integer-exponent": "DESK-GROWTH",
    "growth-automata": "DESK-GROWTH", "growth-attribution": "DESK-GROWTH",
    "growth-journal": "DESK-GROWTH", "growth-corrections": "DESK-GROWTH",
    "reserve-vector": "DESK-RESERVE", "reserve-unique": "DESK-RESERVE", "reserve-trees": "DESK-RESERVE",
    "reserve-starts": "DESK-RESERVE", "reserve-whole": "DESK-RESERVE",
    "reserve-fraction": "DESK-RESERVE", "reserve-cutoff": "DESK-RESERVE",
    "reserve-ratio": "DESK-RESERVE", "reserve-upper": "DESK-RESERVE",
    "reserve-families": "DESK-RESERVE", "reserve-sizes": "DESK-RESERVE",
    "reserve-denominator": "DESK-RESERVE", "reserve-automata": "DESK-RESERVE",
}

# The statements of this repository that the comparison reads. A fragment
# must occur in the file. Line numbers are left out so that unrelated edits
# to these files leave the check alone.
LOCAL = {
    "research/frame/DeskGrowth.lean": (
        "def scale (a : ℝ) (d t : ℕ) : ℝ := a^t * ((t+1)^d : ℕ)",
        "theorem classification (pos : ∀ i, 0 < k i) (start : D.Nonempty) :",
        "IsGreatest {b : ℝ | ∃ μ : ℂ, DeskSpectrum.Root D f k μ ∧ b = ‖μ‖} a ∧",
        "1 ≤ a ∧ d < Fintype.card S ∧ 0 < A ∧ 0 < B ∧",
        "∀ t ≥ d + Fintype.card S,",
        "(width D f k t : ℝ) ≤ scale a d t * A ∧",
        "scale a d t ≤ B * (width D f k t : ℝ) := by"),
    "research/frame/DeskThreshold.lean": (
        "def Test :=",
        "(b * v y - need D f k h y) * k a",
        "theorem finite (pos : ∀ a, 0 < k a) (start : D.Nonempty)",
        "Test D f k (Fintype.card S) b ↔ c < log b :="),
    "research/frame/DeskPole.lean": (
        "def Order (D : Finset S) (f : I → S → S) (k : I → ℕ) (a : ℝ) (n : ℕ) :=",
        "theorem rule (pos : ∀ i, 0 < k i) (start : D.Nonempty) :",
        "Order D f k a (d+1) ∧ d < Fintype.card S ∧ 0 < A ∧ 0 < B ∧"),
    "research/frame/DeskRate.lean": (
        "def width (t : ℕ) := univ.sup (need D f k t)",
        "def Rate (c : ℝ) := Tendsto (fun t : ℕ => cost D f k t / t) atTop (𝓝 c)"),
    "research/frame/DeskSpectrum.lean": (
        "def Root (μ : ℂ) := ∃ (p : S → Option I) (z : S → ℂ), (∃ y, z y ≠ 0) ∧",
        "theorem maximum (pos : ∀ a, 0 < k a) (start : D.Nonempty)"),
    "research/frame/StationaryPlay.lean": (
        "theorem sameTime (D : Finset S) (f : I → S → S) (k : I → ℕ)",
        "(width D f k t : ℝ) ≤ K * play D f k (fun _ => p) t y := by",
        "theorem simultaneous (D : Finset S) (f : I → S → S) (k : I → ℕ) :"),
    "research/frame/DeskForever.lean": (
        "(∀ x ∈ D, 1 ≤ u x) ∧ ∀ a y, (∑ x ∈ univ.filter (fun x => f a x = y), u x) ≤ u y * k a",),
    "research/frame/ReserveDesk.lean": (
        "theorem gap (hm : 2 ≤ m) :",
        "(∃ v, RealReserve univ (@move m) (Allow m) v ∧ ∀ x, v x ≤ 3) ∧",
        "(∀ W, Forever m W ↔ budget m ≤ W) ∧",
        "3 * (budget m : ℤ) = 5 * 2^m + (-1)^m := by"),
    "research/frame/TwoWheel.lean": (
        "theorem whole (p W : ℕ) : Forever p W ↔ width p ≤ W := by",
        "theorem fractional (p : ℕ) (W : ℝ) :",
        "(∃ v, RealReserve univ (@move p) (tickets p) v ∧ ∀ x, v x ≤ W) ↔ 2 ≤ W := by",
        "theorem size (p : ℕ) : 3*(width p : ℤ) = 20*2^p - 2*(-1)^p := by",
        "theorem example23 : Forever 18 1747626 ∧ ¬Forever 18 1747625 := by"),
    "research/frame/EqualDenominator.lean": (
        "theorem common : (∀ b, (∑ i : Fin 7, weights b i.castSucc) = 54 ∧",
        "theorem exact (b : Bool) (W : ℕ) :"),
    # The sentences the write-up reworded, as they now stand.
    "research/frame/growth/row_play.md": (
        "reads the original game paper and the growth literature. Every",
        "lines 2393–2406, reports the same. Neither of those two papers was",
        "rounded machine at base one, arbitrary starts, the wiring at every",
        "nonnegative family and does not satisfy our sign and row restrictions.",
        "given family, because that family need not be closed under interchange"),
    "research/frame/growth/stationary.md": (
        "integer to fractional ratio is therefore **min T / g**. Whenever",
        "Kari 2003 and Chung 2005 were read and state neither."),
    "research/frame/growth/reserve.md": (
        "It makes no claim about physical heat or publication priority.",),
    "research/frame/growth/review.tex": (
        "Theorem 3. The rounded order at base one was not found. No priority is claimed.",
        r"\boxed{W_T=\Theta\big((T+1)^{m-1}\lambda^T\big)}"),
    "docs/review-handoff.md": (
        "The rounded order at base one was not found.",
        "The cutoff at two and the two families were not found."),
}
# What the write-up has to keep saying while the record stays as it is.
README = ("December 17, 2026", "A search can document what it found", "No obligation is discharged by this note",
          "## What this does not establish", "## Proposed wording", "Theorem 3.6", "Proposition 4.1",
          "Lemma 2.8", "status 2")
# A verdict is one of four phrases. The write-up may not go beyond them.
BARRED = ("novel", "is new", "are new", "for the first time", "priority is established", "nobody has")


def lines(text):
    """page:line -> the line with runs of white space collapsed."""
    out, n = {}, 0
    for page, chunk in enumerate(text.split("\f"), 1):
        for row in chunk.split("\n"):
            n += 1
            out[f"{page}:{n}"] = " ".join(row.split())
        n -= 1
    return out


def count(text, words):
    return {word: text.lower().count(word) for word in words}


def snapshot(name, raw, text):
    link, version, required = PAPERS[name]
    rows = lines(text)
    kept = {}
    for key, fragment in required.items():
        if fragment not in rows.get(key, ""):
            raise ValueError(f"{name} {key} lacks {fragment}")
        kept[key] = rows[key]
    return dict(link=link, version=version, sha256=sha256(raw).hexdigest(), statements=kept)


def fetch(link):
    raw = check_output(["curl", "-sSL", "--fail", link])
    return raw, check_output(["pdftotext", "-layout", "-", "-"], input=raw).decode()


def digest(value):
    if len(bytes.fromhex(value)) != 32:
        raise ValueError("Not a SHA-256 digest")


def validate(data, online=False):
    if (set(data["papers"]) != PAPERS.keys() or set(data["screened"]) != SCREENED.keys()
            or set(data["refused"]) != set(REFUSED) or set(data["unread"]) != set(UNREAD)
            or set(data["clauses"]) != CLAUSES.keys() or set(data["rounding"]) != set(ROUNDING)):
        raise ValueError("Incomplete source inventory")
    if data["read"] != READ:
        raise ValueError("The record is dated December 17, 2026")
    for name, (link, version, required) in PAPERS.items():
        item = data["papers"][name]
        digest(item["sha256"])
        if (item["link"] != link or item["version"] != version or item["read"] != LATER.get(name, READ)
                or not item["title"] or set(item["statements"]) != set(required)
                or any(fragment not in item["statements"][key] for key, fragment in required.items())):
            raise ValueError(f"Source evidence differs for {name}")
        if online:
            raw, text = fetch(link)
            fresh = snapshot(name, raw, text)
            if any(fresh[k] != item[k] for k in fresh):
                raise ValueError(f"Full text differs for {name}")
            if name in ROUNDING and count(text, ("round", "ceil")) != data["rounding"][name]:
                raise ValueError(f"Rounding count differs for {name}")
    for name, link in SCREENED.items():
        item = data["screened"][name]
        digest(item["sha256"])
        if (item["link"] != link or item["read"] != READ or set(item["words"]) != set(WORDS)
                or any(type(n) is not int or n < 0 for n in item["words"].values())):
            raise ValueError(f"Screening record differs for {name}")
        if online:
            raw, text = fetch(link)
            if sha256(raw).hexdigest() != item["sha256"] or count(text, WORDS) != item["words"]:
                raise ValueError(f"Screened text differs for {name}")
    for name in ROUNDING:
        found = data["rounding"][name]
        if set(found) != {"round", "ceil"} or any(type(n) is not int or n < 0 for n in found.values()):
            raise ValueError(f"Rounding count differs for {name}")
    # The one hit is the word "around". A further hit has to be read before the
    # verdict on rounding can stand.
    if sum(sum(found.values()) for found in data["rounding"].values()) != 1 or data["rounding"]["jpb"]["round"] != 1:
        raise ValueError("Read the new mention of rounding")
    if len(data["searches"]) != SEARCHES or any(
            not row["index"] or not row["query"] or type(row["listed"]) is not list for row in data["searches"]):
        raise ValueError("Search record differs")
    for host in REFUSED:
        row = data["refused"][host]
        if not row["response"] or not row["wanted"] or type(row["requests"]) is not int:
            raise ValueError(f"Refusal record differs for {host}")
    for name in UNREAD:
        row = data["unread"][name]
        if not row["citation"] or not row["tried"] or not row["named_by"]:
            raise ValueError(f"Say what was tried for {name}")
    clauses(data)


def clauses(data):
    for name, obligation in CLAUSES.items():
        row = data["clauses"][name]
        if (row["obligation"] != obligation or row["aspect"] not in ASPECTS
                or row["verdict"] not in VERDICTS or row["status"] not in STATUS
                or not row["ours"] or not row["relation"]):
            raise ValueError(f"Clause {name} is not in the agreed form")
        for path, fragment in row["local"]:
            if fragment not in LOCAL.get(path, ()):
                raise ValueError(f"Clause {name} quotes an unchecked local statement")
        for paper, key in row["prior"]:
            if key not in data["papers"].get(paper, {}).get("statements", {}):
                raise ValueError(f"Clause {name} cites a line that was not recorded")
        if any(source not in data["unread"] for source in row["needs"]):
            raise ValueError(f"Clause {name} needs a source outside the record")
        # A clause that rests on an unread source cannot be called verified,
        # and a clause is not left open without naming what is missing.
        if bool(row["needs"]) != (row["status"] == "not verified"):
            raise ValueError(f"Clause {name}: status and unread sources disagree")
        if row["status"] == "verified" and not (row["prior"] and row["local"]):
            raise ValueError(f"Clause {name} is called verified without a line on each side")
    for obligation in OBLIGATIONS:
        seen = {row["aspect"] for row in data["clauses"].values() if row["obligation"] == obligation}
        if seen != set(ASPECTS):
            raise ValueError(f"{obligation} lacks a clause on {sorted(set(ASPECTS) - seen)}")
    used = {paper for row in data["clauses"].values() for paper, _ in row["prior"]}
    if used != PAPERS.keys():
        raise ValueError(f"No clause uses {sorted(PAPERS.keys() - used)}")


def open_clauses(data):
    return sorted(name for name, row in data["clauses"].items() if row["status"] == "not verified")


def scope(root=ROOT):
    for path, fragments in LOCAL.items():
        text = (root / path).read_text()
        for fragment in fragments:
            if fragment not in text:
                raise ValueError(f"{path} lacks {fragment}")


def rows(n, buttons):
    """For each destination the rows on offer: its identity row and, for each
    button, the incoming row divided by the allowance."""
    out = []
    for y in range(n):
        own = [tuple(Fraction(int(s == y)) for s in range(n))]
        for target, allowance in buttons:
            own.append(tuple(Fraction(int(target[s] == y), allowance) for s in range(n)))
        out.append(tuple(own))
    return out


def widths(n, buttons, last, extra=None):
    """Largest count at each time with every place a start. Counts are rounded
    up at every step. With `extra` the step adds that number and does not round."""
    options, row, out = rows(n, buttons), [Fraction(1)]*n, []
    for _ in range(last + 1):
        out.append(max(row))
        best = [max(sum(a*b for a, b in zip(r, row)) for r in own) for own in options]
        row = [Fraction(ceil(v)) for v in best] if extra is None else [v + extra for v in best]
    return out


@lru_cache(maxsize=None)
def radius(block):
    """Spectral radius of an irreducible nonnegative matrix. The identity is
    added and the sum squared fifty times, with the scale kept apart."""
    n = len(block)
    if n == 1:
        return float(block[0][0])
    m = [[float(block[i][j]) + (i == j) for j in range(n)] for i in range(n)]
    total = 0.0
    for step in range(50):
        top = max(map(max, m))
        total += log(top) / 2**step
        m = [[x/top for x in row] for row in m]
        m = [[sum(m[i][k]*m[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    return exp(total + log(max(map(max, m))) / 2**50) - 1


def degree(table):
    """The largest radius of a class of a nonnegative matrix and the largest
    number of classes of that radius on one chain. This is the degree of the
    dynamic programming literature."""
    n = len(table)
    reach = [[i == j or table[i][j] > 0 for j in range(n)] for i in range(n)]
    for k in range(n):
        for i in range(n):
            for j in range(n):
                reach[i][j] = reach[i][j] or (reach[i][k] and reach[k][j])
    groups = []
    for i in range(n):
        group = tuple(j for j in range(n) if reach[i][j] and reach[j][i])
        if group not in groups:
            groups.append(group)
    size = {g: radius(tuple(tuple(table[i][j] for j in g) for i in g)) for g in groups}
    top, best = max(size.values()), {}

    def chain(g):
        if g not in best:
            later = [chain(h) for h in groups if h != g and reach[g[0]][h[0]]]
            best[g] = (abs(size[g] - top) < 1e-9) + max(later, default=0)
        return best[g]
    return top, max(chain(g) for g in groups)


def order(n, buttons):
    """Largest radius over all row choices, and one less than the largest
    degree among the choices that attain it."""
    found = [degree(choice) for choice in product(*rows(n, buttons))]
    top = max(r for r, _ in found)
    return top, max(d for r, d in found if abs(r - top) < 1e-9) - 1


def primitive(arrivals, out):
    """The positive whole vector p without common divisor with
    out[v] p[v] = sum of p over the arrivals at v, for a strongly connected graph."""
    n = len(arrivals)
    m = [[Fraction(0)]*n for _ in range(n)]
    for v in range(n):
        m[v][v] += out[v]
        for x in arrivals[v]:
            m[v][x] -= 1
    a, k = [row[1:] + [-row[0]] for row in m[1:]], n - 1
    for c in range(k):
        pivot = next(r for r in range(c, k) if a[r][c] != 0)
        a[c], a[pivot] = a[pivot], a[c]
        a[c] = [x / a[c][c] for x in a[c]]
        for r in range(k):
            if r != c and a[r][c] != 0:
                a[r] = [x - a[r][c]*y for x, y in zip(a[r], a[c])]
    p = [Fraction(1)] + [a[r][k] for r in range(k)]
    if min(p) <= 0 or any(sum(x*y for x, y in zip(row, p)) != 0 for row in m):
        raise ValueError("No positive balanced vector")
    whole = [int(x * reduce(lcm, (y.denominator for y in p))) for x in p]
    return [x // reduce(gcd, whole) for x in whole]


def book(m):
    """Arrival lists of the family in reserve.md, m + 2 open places."""
    return [[m+1], [0, m, m+1]] + [[i-2, i-1] for i in range(2, m+2)]


def second(p):
    """Arrival lists of the family in two_wheel.md, p + 4 open places."""
    lists = [[a-2, a-1] for a in range(p+4)]
    lists[0], lists[1], lists[p+2] = [p+2], [0, p+3], [p, p+1, p+3]
    return lists


def path(n):
    """Figure 1 of the coEulerian paper: two edges to the right, three to the left."""
    return [[v-1]*2*(v > 0) + [v+1]*3*(v < n) for v in range(n+1)], [2] + [5]*(n-1) + [3]


A, B, C, D = range(4)
# The tables of review.tex with the base and degree printed there.
DESKS = {
    "fibonacci": (3, (((A, A, C), 1), ((B, C, C), 1)), (1 + 5**0.5)/2, 0),
    "quadratic": (3, (((B, B, C), 1), ((A, C, C), 1)), 1, 2),
    "three halves": (3, (((A, A, A), 2), ((B, B, C), 1)), 1.5, 0),
    "four places": (4, (((A, A, C, D), 1), ((B, B, C, D), 1), ((C, C, C, C), 1), ((D, D, D, D), 1)), 2, 1),
    "second desk, one ticket": (4, (((C, D, C, C), 1), ((D, C, D, D), 1)), 2, 0),
    "second desk, two tickets": (4, (((C, D, C, C), 2), ((D, C, D, D), 2)), 1, 1),
    "second desk, three tickets": (4, (((C, D, C, C), 3), ((D, C, D, D), 3)), 1, 0),
    "first desk, two tickets": (4, (((C, C, C, D), 2), ((D, D, C, D), 2)), 1, 0),
}


def cases():
    # The degree of the dynamic programming literature, computed from classes
    # and chains of the best row choice, against the rounded widths.
    for name, (n, buttons, base, power) in DESKS.items():
        top, found = order(n, buttons)
        if abs(top - base) > 1e-9 or found != power:
            raise ValueError(f"Base and degree for {name}")
        seen = widths(n, buttons, 40)
        scaled = [float(w) / ((t+1)**power * base**t) for t, w in enumerate(seen)]
        if not 0.3 < min(scaled[n+power:]) <= max(scaled[n+power:]) < 3:
            raise ValueError(f"Rounded width for {name}")
    fib = [1, 1]
    while len(fib) < 44:
        fib.append(fib[-1] + fib[-2])
    exact = {"fibonacci": lambda t: fib[t+1], "quadratic": lambda t: 1 + t*(t+1)//2,
             "four places": lambda t: (t+1)*2**t, "second desk, one ticket": lambda t: 2**(t+1) - 1,
             "second desk, two tickets": lambda t: t + 1, "second desk, three tickets": lambda t: 1,
             "first desk, two tickets": lambda t: min(t+1, 2)}
    for name, formula in exact.items():
        n, buttons, _, _ = DESKS[name]
        if widths(n, buttons, 40) != [formula(t) for t in range(41)]:
            raise ValueError(f"Printed width for {name}")
    # Rounding up adds less than one. Above base one that bound changes the
    # width by a bounded factor. At base one it turns a bounded width into a
    # linear one, so the rounded statement there is not a corollary of it.
    n, buttons, base, _ = DESKS["three halves"]
    loose, tight = widths(n, buttons, 40, extra=1), widths(n, buttons, 40)
    if not all(tight[t] <= loose[t] < 3*tight[t] for t in range(41)):
        raise ValueError("Rounding bound above base one")
    n, buttons, _, _ = DESKS["first desk, two tickets"]
    if not (max(widths(n, buttons, 40)) == 2 and widths(n, buttons, 40, extra=1)[40] > 40):
        raise ValueError("Rounding bound at base one")
    # The whole reserves of the two families are primitive period vectors.
    for m in range(2, 9):
        u, sign = primitive(book(m), [2]*(m+2)), (-1)**m
        if 3*max(u) != 5*2**m + sign or 3*min(u) != 2**(m+1) + sign or max(u) > 3*min(u):
            raise ValueError("Primitive vector of the first family")
    for p in range(7):
        u = primitive(second(p), [2]*(p+4))
        if 3*max(u) != 20*2**p - 2*(-1)**p or max(u) != 2*min(u):
            raise ValueError("Primitive vector of the second family")
    if max(primitive(book(20), [2]*22)) != 1747627 or max(primitive(second(18), [2]*22)) != 1747626:
        raise ValueError("The two 23-place examples")
    # A published example whose least entry is exponential. Its outdegrees are
    # 2, 5 and 3 with repeated edges, and its largest to least ratio grows.
    for n in (3, 6):
        lists, out = path(n)
        if primitive(lists, out) != [2**v * 3**(n-v) for v in range(n+1)]:
            raise ValueError("Published path example")


def write_up(data, text):
    for part in README:
        if part not in text:
            raise ValueError(f"Revisit the write-up: {part}")
    for name, (_, version, _) in PAPERS.items():
        if version not in text:
            raise ValueError(f"The write-up omits {version}")
    for host in REFUSED:
        if host not in text:
            raise ValueError(f"The write-up omits {host}")
    for name in CLAUSES:
        if f"`{name}`" not in text:
            raise ValueError(f"The write-up omits the clause {name}")
    lowered = text.lower()
    for phrase in BARRED:
        if phrase in lowered:
            raise ValueError(f"The write-up goes beyond the four verdicts: {phrase}")
    for name in open_clauses(data):
        if f"`{name}` | not verified" not in text and f"`{name}`: not verified" not in text:
            raise ValueError(f"The write-up does not mark {name} as not verified")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--online", action="store_true")
    args = parser.parse_args(argv)
    data = json.loads((HERE / "sources.json").read_text())
    validate(data, args.online)
    scope()
    cases()
    write_up(data, (HERE / "README.md").read_text())
    print("Checked source lines, local statements and examples for the growth and reserve comparisons.")
    left = open_clauses(data)
    if left:
        print("Not verified: " + ", ".join(left))
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
