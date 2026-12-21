# The growth law and the reserve gap against prior statements

December 17, 2026. Every source below was fetched and read on that day,
except nine read on December 19, 2026, listed under
[Read on December 19](#read-on-december-19).
[sources.json](sources.json) holds the link, version, SHA-256 and the
relied-on lines for each file, the searches, the hosts that did not
serve a file and the works that were named and not read.
[verify.py](verify.py) checks that record, the local statements quoted
here and the worked examples.

No obligation is discharged by this note. It supplies the comparison
that DESK-GROWTH and DESK-RESERVE ask for and names what it leaves open.
All 28 of its clauses have a verdict from works that were read; the
last four were read on December 19 (below). `verify.py` exits with
status 2 if any clause is marked not verified.

A search can document what it found. It cannot certify that no one else
has done something. "Not found" below always means: not found in the
sources read and the searches listed.

## Verdict

**DESK-GROWTH.** Without rounding, the growth law is already known.
Theorem 3.6 of W. H. M. Zijm's 1982 thesis gives, for a finite set of
nonnegative matrices with independently chosen rows and a strictly
positive start, the base as the largest spectral radius, a whole
exponent, two-sided bounds, and one matrix of the set that attains both.
Theorem 3 of V. Bui's 2022 paper gives the same two-sided bound for the
largest product of any finite set of nonnegative matrices. With
rounding, the order follows directly from these theorems when the base
exceeds one. At base one the rounded order was not found, and the
direct reduction loses one power there, as an example below shows. The pole form of the
exponent, the explicit first time for arbitrary starts and the strict
threshold test differ from the sources in named ways. No source read
has the storage reading or rounds the recursion. That independent rows
make the joint radius the largest radius of a member is Theorem 2 of
Blondel and Nesterov 2009, the paper `row_play.md` credits.

**DESK-RESERVE.** The whole reserve is already known under another
name: it is the primitive period vector of a strongly connected
directed graph (Björner and Lovász 1992, Proposition 4.1), and its tree
form, tree counts divided by their greatest common divisor, is Lemma 2.8
of Farrell and Levine with the sentence that follows it. The real
optimum is the principal ratio of the stationary distribution. The
quotient "least tree count over g" follows directly from those
statements. The cutoff at two, the two families with two edges out of
every place, and the pair with equal denominators were not found.

## How to read the record

Locations in `sources.json` are `page:line` in the output of
`pdftotext -layout` on the fetched PDF, with pages counted by form
feeds and lines counted through the whole output, both from one. In the
prose below a page is the printed page for the thesis, the 1980 paper
and the 1992 paper, and the file's page otherwise; a line is always the
line of the record.

The thesis and the 1980 paper are scans. Their recorded lines follow
the files' own text layer, misreadings included. The displayed
inequality of Theorem 3.6(c) is missing from that layer. It was read
from the page image of file page 66 (printed page 57):
`c1 u_i <= x(n)_i / (binom(n, k-1) s^n) <= c2 u_i` for `i` in `D(k)`,
`k = 1, ..., v`, where `s` is the largest spectral radius. The record
holds the line before it, "Then there exist constants".

arXiv may regenerate a PDF. If a digest changes while every recorded
line still matches, the record needs a new digest and no other change.

## DESK-GROWTH

### The repository's statement

- `DeskGrowth.classification` in
  [DeskGrowth.lean](../../DeskGrowth.lean). For positive allowances and
  a nonempty start set there are a real `a`, a whole `d` and positive
  `A`, `B` such that `a` is the largest modulus of a root over all row
  choices, `1 <= a`, `d` is less than the number of places, and for
  every `t >= d + n` the rounded width `W_t` satisfies
  `W_t <= A (t+1)^d a^t` and `(t+1)^d a^t <= B W_t`.
- `DeskPole.rule` in [DeskPole.lean](../../DeskPole.lean). The same
  with `Order D f k a (d+1)`: the discounted response has a pole of
  order `d + 1` at `a`.
- `DeskThreshold.finite` in [DeskThreshold.lean](../../DeskThreshold.lean).
  For `b > 1`, the test at time `n` holds exactly when the rate is
  below `log b`.
- `StationaryPlay.sameTime` and `StationaryPlay.simultaneous` in
  [StationaryPlay.lean](../../StationaryPlay.lean). One row choice used
  at every step reaches the rounded width up to a constant at every
  time.
- [review.tex](../review.tex) prints the law as
  `W_T = Θ((T+1)^(m-1) λ^T)`.

The width is the largest rounded count. One step replaces the count at
each place by the largest of itself and, for each button, the sum of
the counts arriving there divided by the allowance, and then rounds up.

### Closest prior statements

1. W. H. M. Zijm, *Nonnegative matrices in dynamic programming*, thesis,
   Eindhoven, 29 January 1982 (Mathematisch Centrum, 1982),
   [file](https://ir.cwi.nl/pub/32056/32056D.pdf). Theorem 3.6, printed
   pages 56 and 57. For a finite set `K` of square nonnegative matrices
   with the product property, let `s` be the largest spectral radius and
   `v` the largest degree among members of radius `s`. Then (b) one
   member has radius `s` and degree `v`, with strictly positive vectors
   on the blocks of a partition `D(v), ..., D(0)`; (c) for a strictly
   positive start and `x(n) = max P x(n-1)`, each coordinate in `D(k)`
   lies between constant multiples of `binom(n, k-1) s^n`, and the
   coordinates in `D(0)` are of smaller order. The degree is the length
   of the longest chain of basic classes (pages 27 and 28) and equals
   the index (page 38).
2. K. Sladký, *Bounds on discrete dynamic programming recursions I*,
   Kybernetika 16 (1980) 526-547,
   [file](https://www.kybernetika.cz/content/1980/6/526/paper.pdf).
   The same recursion and product property (page 526). Theorem 3.2
   reaches a best decision vector by policy improvement, Theorem 4.1
   bounds `x(n)` for `x(0) > 0`, and Remark 4.4 bounds every product of
   a finite set of nonnegative matrices by `n^(v-1) s^n` after closing
   the set under row interchange.
3. V. Bui, *On the joint spectral radius of nonnegative matrices*,
   [arXiv:2104.13073v3](https://arxiv.org/abs/2104.13073v3), 5 September
   2022. Theorem 3, page 6: for a finite set of nonnegative matrices
   with joint radius `λ > 0` there is a whole `r` with
   `const n^r λ^n <= ||Σ^n|| <= const n^r λ^n` for every `n`. The proof
   takes `r` as one less than the largest number of components with
   radius `λ` on a chain of the dependency graph of the whole set.
4. E. Asarin and five coauthors, *Entropy games and matrix
   multiplication games*,
   [arXiv:1506.04885v3](https://arxiv.org/abs/1506.04885v3). Page 3,
   equation (2): for a set with independent rows the joint spectral
   radius is the largest spectral radius of a member, stated with a
   reference to Theorem 2 of Nesterov and Protasov 2013. Lemma 17,
   page 10: the radius is below `α` exactly when some `v > 0` has
   `Av < αv` for every member. Theorem 13, page 9: constant optimal
   strategies.
5. R. Jungers, V. Protasov and V. Blondel, *Efficient algorithms for
   deciding the type of growth of products of integer matrices*,
   [arXiv:cs/0604047v1](https://arxiv.org/abs/cs/0604047v1). Theorem 3,
   page 12: for nonnegative integer matrices of joint radius one the
   largest product grows as `t^k` with whole `k <= n - 1`. Page 15: the
   best products need not be powers of one product.
6. I. Bondarenko, *Dynamics of piecewise linear maps and sets of
   nonnegative matrices*,
   [arXiv:math/0606047v2](https://arxiv.org/abs/math/0606047v2).
   Page 2: `a_n ∼ b_n` means each is at most a constant times the other
   for all large `n`. Pages 3 and 11: in a set closed under row
   interchange some member `C` has `A^n v` at most a constant times
   `C^n v` for every member `A`.
7. J. Varney and I. D. Morris, *On marginal growth rates of matrix
   products*, [arXiv:2209.00449v1](https://arxiv.org/abs/2209.00449v1).
   Theorem 5 and Corollary 6.1, page 19: a pair of matrices with growth
   `n^(1/3)`, built from a block with entries `sin θ`, `−sin θ` and
   `cos θ − 1`.
8. D. Krieger, N. Rampersad and J. Shallit, *Finding the growth rate of
   a regular language in polynomial time*,
   [arXiv:0711.4990v1](https://arxiv.org/abs/0711.4990v1). The count is
   of words accepted by an automaton.

### Rounding

No source read rounds. This note supplies the following reduction. It
is not in Lean.

Rounding up adds less than one to each count. Add one place that keeps
the value one and feeds every other place with weight one. The enlarged
set is finite, nonnegative and still has independent rows, and its
recursion bounds the rounded counts from above. The unrounded recursion
bounds them from below. The added place is a class of radius one below
every other class.

- The base is unchanged, because the old base is at least one.
- If the base exceeds one, the added class is not of largest radius, the
  degree is unchanged, and Theorem 3.6 gives the rounded order.
- If the base is one, the added class lengthens every chain by one and
  the theorem gives exponent `d + 1` only. The loss is real. On the
  first four-place desk with two tickets the rounded width stays at two
  while the recursion with one added at every step grows linearly.

`verify.py` recomputes this on the tables of `review.tex`: the degree
from classes and chains over all row choices equals the printed
exponent for all eight, and the two effects of the added place appear
as stated.

### Clause by clause

| Aspect | Clause | Status | Verdict | Closest statement |
| --- | --- | --- | --- | --- |
| model | `growth-operator` | verified | already known | Thesis page 4; 1980 paper page 526; 2008 paper page 2; 2015 paper page 2 |
| hypotheses | `growth-starts` | verified | differs in a named way | Sources assume a strictly positive start. The repository allows any nonempty start set |
| hypotheses | `growth-rounding` | verified | not found | No source read rounds the recursion |
| quantity | `growth-base` | verified | follows directly from a known result | Theorem 3.6; 2015 paper equation (2); the added place |
| quantity | `growth-order-above-one` | verified | follows directly from a known result | Theorem 3.6(c); Bui's Theorem 3; the added place |
| quantity | `growth-order-at-one` | verified | not found | The reduction gives `d + 1`. Integer matrices of radius one: 2006 paper, Theorem 3 |
| quantity | `growth-one-table` | verified | differs in a named way | Theorem 3.6(b) without rounding. The repository compares with the rounded width |
| constants | `growth-degree-rule` | verified | differs in a named way | Same number as the longest chain of classes of largest radius. The pole form is the repository's |
| quantity | `growth-threshold` | verified | differs in a named way | 2015 paper, Lemma 17, equation (12). The repository subtracts the counts at time `n` |
| range | `growth-times` | verified | differs in a named way | Sources give constants for a positive start. The repository names the first time `d + n` |
| hypotheses | `growth-integer-exponent` | verified | already known | Bui's Theorem 3. The exponent one third needs entries of both signs |
| model | `growth-automata` | verified | not found | Automata sources count paths, words or plays |
| hypotheses | `growth-attribution` | verified | already known | Theorem 2 and abstract of Blondel and Nesterov 2009. The minimum in the 2015 paper's equation (2) rests on the unread 2013 paper |
| range | `growth-journal` | verified | already known | The thesis and the 1980 paper. The 1984 article defers the expansion; the 1975 article proves index = longest chain. The 1982 article was not read; no priority is claimed |
| constants | `growth-corrections` | verified | not found | The 2008 journal text agrees with its preprint; no update notices. The book relies on the arXiv versions of the 2022 and 2025 papers |

The full text of each clause, with the lines on both sides, is in
`sources.json`.

## DESK-RESERVE

### The repository's statement

- `ReserveDesk.gap` in [ReserveDesk.lean](../../ReserveDesk.lean). For
  `m >= 2` a real reserve with every entry at most 3 exists, a whole
  reserve within `W` exists exactly when `budget m <= W`, and
  `3 budget m = 5·2^m + (−1)^m`.
- `TwoWheel.whole`, `TwoWheel.fractional`, `TwoWheel.size` and
  `TwoWheel.example23` in [TwoWheel.lean](../../TwoWheel.lean). For the
  second family the whole optimum is `width p` with
  `3 width p = 20·2^p − 2(−1)^p`, the real optimum is exactly 2, and at
  23 places the optimum is 1,747,626.
- `EqualDenominator.common` and `EqualDenominator.exact` in
  [EqualDenominator.lean](../../EqualDenominator.lean). Two seven-place
  walks with the same denominator 54 have whole optima 10 and 12.
- [stationary.md](../stationary.md). With `T(i)` the number of trees
  ending at `i` and `g` their greatest common divisor, the whole
  optimum is `max T / g`, the real optimum is `max T / min T`, and the
  quotient is `min T / g`, at most `2^(n-2)` whenever there is a gap.

### Closest prior statements

1. A. Björner and L. Lovász, *Chip-firing games on directed graphs*,
   J. Algebraic Combin. 1 (1992) 305-328,
   [file](https://link.springer.com/content/pdf/10.1023/A:1022467132614.pdf).
   Page 317: a period vector is a nonnegative integral `v` with
   `Lv = 0`, and it is primitive if its entries have no common divisor.
   Proposition 4.1: every strongly connected digraph has a unique
   primitive period vector, strictly positive, and all period vectors
   are its multiples. The period length is the sum of its entries.
   Page 321: the period length can be exponentially large, with an
   example credited to Eriksson, and the proof of Proposition 4.10
   bounds each entry by Hadamard's inequality in the largest outdegree.
2. M. Farrell and L. Levine, *CoEulerian graphs*,
   [arXiv:1502.04690v3](https://arxiv.org/abs/1502.04690v3). Page 7,
   Lemma 2.8: the tree counts `κ` satisfy `Δκ = 0`; the next sentence:
   `κ / M` is the unique primitive period vector, `M` the greatest
   common divisor of the counts. Lemma 2.9: the entry at `s` is the
   order of a named element of the sandpile group with sink `s`.
   Pages 3 and 4: on a path with two edges to the right and three to
   the left the entries are `2^v 3^(n-v)`.
3. M. Skomra, *Optimal bounds for bit-sizes of stationary distributions
   in finite Markov chains*,
   [arXiv:2109.04976v1](https://arxiv.org/abs/2109.04976v1). Theorem
   1.1, page 3: the common denominator of the stationary distribution
   is at most `min{nD, nM^(n-1)}`. Page 9, inequality (5): the weight
   of the trees ending at one vertex is at most one. Proposition 3.2:
   the bound is approached as `M` grows.
4. S. Aksoy, F. Chung and X. Peng, *Extreme values of the stationary
   distribution of random walks on directed graphs*,
   [arXiv:1602.01162v1](https://arxiv.org/abs/1602.01162v1). Page 1:
   the principal ratio is the largest over the least stationary value.
   Page 2: a bound `k^d` by largest outdegree and diameter, reported
   from a 2005 paper. Page 4: regular graphs have ratio one, and
   Theorem 1 gives the extreme ratio over all graphs as
   `(2/3 + o(1))(n−1)!`.
5. V. Gusev and E. Pribavkina, *On synchronizing colorings and the
   eigenvectors of digraphs*, LIPIcs.MFCS.2016.48,
   [file](https://drops.dagstuhl.de/storage/00lipics/lipics-vol058-mfcs2016/LIPIcs.MFCS.2016.48/LIPIcs.MFCS.2016.48.pdf).
   Page 3: the integer eigenvector of a graph of constant outdegree,
   with its use credited to Friedman 1990. Theorem 16, page 11: a
   reset threshold bounded by the sum of that eigenvector.
6. T. V. Pham, *Orbits of rotor-router operation and stationary
   distribution of random walks on directed graphs*,
   [arXiv:1403.5875v8](https://arxiv.org/abs/1403.5875v8). Page 1: the
   stationary distribution as the frequency of vertices in a rotor walk.

### Read on December 19

The first five were found on author and university pages; the last
four were supplied by the owner, three as files and one as page images.
All nine were read on December 19, 2026. Pages are the printed pages; the record keeps the
file's `page:line`.

1. V. D. Blondel and Yu. Nesterov, *Polynomial-time computation of the
   joint spectral radius for some sets of nonnegative matrices*,
   SIAM J. Matrix Anal. Appl. 31 (2009) 865-876, published text, from
   [the first author's page](https://perso.uclouvain.be/vincent.blondel/publications/09BN.pdf).
   Abstract, page 865, and introduction, page 866: with independent row
   uncertainties the joint spectral radius is the largest spectral
   radius of the matrices in the set. Theorem 2, page 872, proves it in
   column form, with the maximum over the convex hull and, when problem
   (2.4) has a solution, over the set itself; page 868 carries it over
   to rows. The paper has no lower spectral radius.
2. R. Jungers, V. Protasov and V. Blondel, the 2008 paper above,
   Linear Algebra Appl. 428 (2008) 2296-2311, published text, from
   [the third author's page](https://perso.uclouvain.be/vincent.blondel/publications/08JPB.pdf).
   Theorem 3, pages 2305-2306, and the bound `k <= n - 1` state the
   same constants and exponent as the preprint.
3. J. Kari, *Synchronizing finite automata on Eulerian digraphs*,
   Theoret. Comput. Sci. 295 (2003) 223-232, published text, from
   [an ENS Lyon course page](https://perso.ens-lyon.fr/eric.thierry/Graphes2010/roadcoloring-kari.pdf).
   Page 226: the integer weights of a graph of constant outdegree, and
   Fig. 1, a graph of outdegree two with weights 2, 1, 2, 2. It has
   loops and a repeated edge, so it lies outside the class of
   `stationary.md`; no bound or cutoff is claimed.
4. F. Chung, *Laplacians and the Cheeger inequality for directed
   graphs*, Ann. Comb. 9 (2005) 1-19, published text, from
   [a UC Davis page](https://math.ucdavis.edu/~saito/data/digraphs/fanchung-lapdigraphs.pdf).
   Page 3: the bound `k^D` by outdegree and diameter, ratio one for
   regular graphs, and Example 2.4, an exponential ratio with outdegree
   not constant. Lemma 6.3, page 11: a further exponential example.
5. J. Friedman, *On the road coloring problem*, the
   [author's preprint](https://www.cs.ubc.ca/~jf/pubs/web_stuff/roadmap.pdf),
   last modified January 26, 1989; not the journal text. Pages 1-2: the
   integer weight vector for outdegree two, used only through its sum,
   which is the number of places when every indegree is two.
6. K. Eriksson, *No polynomial bound for the chip firing game on
   directed graphs*, Proc. Amer. Math. Soc. 112 (1991) 1203-1205,
   published text. Pages 1203-1205: a circuit with a center node, whose
   outdegrees are not constant, and a game whose number of moves grows
   exponentially. No integer eigenvector, ratio or cutoff appears.
7. W. H. M. Zijm, *Generalized eigenvectors and sets of nonnegative
   matrices*, Linear Algebra Appl. 59 (1984) 91-113, published text.
   Page 91: the simultaneous block-triangular decomposition of a set
   closed under interchange of rows. Page 107: for `x(n) = max Px(n−1)`
   only a polynomial bound is stated, and the precise expansion is
   deferred to its reference [17] and the thesis. Page 99 reports
   Rothblum's index theorem.
8. U. G. Rothblum, *Algebraic eigenspaces of nonnegative matrices*,
   Linear Algebra Appl. 12 (1975) 281-292, published text. Theorem
   3.1(2), pages 284-285: the index equals the length of the longest
   chain of classes.
9. J. Friedman, *On the road coloring problem*, Proc. Amer. Math. Soc.
   110 (1990) 1133-1135, published text, read from the three JSTOR page
   images. Pages 1133-1135 have the same weight vector and sum `W` as
   the preprint, Theorem 2.1 and Corollaries 3.2 and 3.3, and nothing on
   single weights, the ratio, a cutoff or a family.

Versions as recorded:

- SIAM J. Matrix Anal. Appl. 31 (2009) 865-876, published text
- Linear Algebra Appl. 428 (2008) 2296-2311, published text
- Theoret. Comput. Sci. 295 (2003) 223-232, published text
- Ann. Comb. 9 (2005) 1-19, published text
- author's preprint, last modified January 26, 1989
- Proc. Amer. Math. Soc. 112 (1991) 1203-1205, published text
- Linear Algebra Appl. 59 (1984) 91-113, published text
- Linear Algebra Appl. 12 (1975) 281-292, published text
- Proc. Amer. Math. Soc. 110 (1990) 1133-1135, published text, from page images

### Clause by clause

| Aspect | Clause | Status | Verdict | Closest statement |
| --- | --- | --- | --- | --- |
| model | `reserve-vector` | verified | already known | Period vector: 1992 paper page 317; 2015 paper equation (1) |
| hypotheses | `reserve-unique` | verified | already known | Proposition 4.1 of the 1992 paper |
| quantity | `reserve-trees` | verified | already known | Lemma 2.8 of the 2015 paper and the sentence after it |
| hypotheses | `reserve-starts` | verified | differs in a named way | Sources put no lower bound on entries and study the sum or the denominator |
| quantity | `reserve-whole` | verified | differs in a named way | Sources bound the sum, single entries or the denominator. The largest entry as a count of settings is the repository's |
| quantity | `reserve-fraction` | verified | already known | Principal ratio: 2016 paper page 1 |
| constants | `reserve-cutoff` | verified | not found | Sources give the least ratio, one, and upper bounds |
| quantity | `reserve-ratio` | verified | follows directly from a known result | Least entry of the primitive vector, by Proposition 4.1, Lemma 2.8 and Lemma 2.9 |
| constants | `reserve-upper` | verified | follows directly from a known result | 2021 paper inequality (5); 1992 paper Proposition 4.10 |
| constants | `reserve-families` | verified | not found | Published exponential examples have unequal outdegrees, repeated edges or growing denominators, and unbounded ratio |
| range | `reserve-sizes` | verified | differs in a named way | Sources are asymptotic over all graphs. The repository is exact for two families |
| quantity | `reserve-denominator` | verified | not found | 2021 paper bounds denominators only |
| model | `reserve-automata` | verified | not found | Friedman 1990, Eriksson 1991, Kari 2003 and Chung 2005 read: none states the cutoff or the families |

`verify.py` recomputes the primitive vector from its defining equations
for both families and for the published path. For the first family the
largest entry is `(5·2^m + (−1)^m)/3` and the least is
`(2^(m+1) + (−1)^m)/3` for `m` from 2 to 8. For the second the largest
entry is `(20·2^p − 2(−1)^p)/3` and is twice the least for `p` from 0
to 6. The two 23-place values are 1,747,627 and 1,747,626. The path
gives `2^v 3^(n-v)`.

## How the search was made

Thirty queries of the arXiv listing and four web searches, each
recorded in `sources.json` with what it returned. Fourteen files were
read for the clauses. Eight more were fetched and searched for five
words; none is relied on.

The words "round" and "ceil" occur once in the eight growth sources, as
"around" in the 2006 paper. For the two scans this count is of the text
layer only and is weak evidence. Their recursions were read on the
pages cited and are over real vectors.

Works named and not read, with what each leaves open:

- Nesterov and Protasov 2013: the minimum half of the 2015 paper's
  equation (2), which no clause relies on.
- Rothblum and Whittle 1982. The book makes no claim about who first
  stated the unrounded law, so `growth-journal` does not rank it.
- The journal texts of the 2022 and 2025 papers and the publishers'
  correction pages. The book relies on the arXiv versions read, so
  `growth-corrections` concerns those.

Hosts that did not serve a file. No host was asked again after a 403.

| Host | Response | Requests |
| --- | --- | --- |
| epubs.siam.org | 403 | 1 |
| pubsonline.informs.org | 403 | 1 |
| www.ams.org | 403 | 1 |
| doi.org | 404 for a DOI formed from the journal's pattern | 1 |
| linkinghub.elsevier.com | redirect page without article text | 1 |
| web.cs.elte.hu | connection closed, twice; the publisher's file was read | 2 |
| dml.cz | 503 on the search page; the journal's own file was read | 1 |
| api.crossref.org | one record served, then 429 | 2 |
| ideas.repec.org | listing served, no working link to the paper | 1 |
| www.sciencedirect.com | 403 for the open page of the 1984 paper, December 19 | 1 |
| research.dial.uclouvain.be | 401, restricted file of the 2013 paper, December 19 | 1 |
| fanchung.ucsd.edu | 403, December 19; the published PDF was read elsewhere | 1 |
| research.tue.nl | 403 for a 1980 memorandum, a different work, December 19 | 1 |

## Proposed wording

These eight replacements have been made. Each item gives the earlier
text and the text that replaced it.

1. [row_play.md](../row_play.md), the first bullet under "How much
   follows from matrix results?". Present: "lines 2393–2406. With
   independent rows, the largest spectral radius of one allowed matrix
   gives the joint spectral radius." The attribution to that paper was
   not verified. Replace the bullet with:

   > * With independent rows, the largest spectral radius of one
   >   allowed matrix gives the joint spectral radius. This is part of
   >   Theorem 3.6 of [Zijm's 1982 thesis](https://ir.cwi.nl/pub/32056/32056D.pdf),
   >   pages 56 and 57. [Asarin and colleagues](https://arxiv.org/abs/1506.04885v3)
   >   state it as equation (2) on page 3 with a reference to Theorem 2
   >   of Nesterov and Protasov, 2013. The bibliography entry for
   >   [Blondel and Nesterov, 2009](https://doi.org/10.1137/080723764)
   >   prove it as Theorem 2, page 872, and state it in their abstract.
   >   Apply the statement to the enlarged set on reachable
   >   places. A button by itself need never realize this maximum.

2. The second bullet. Present: "Here the work is to prove that
   comparison for the rounded machine, construct the wiring at every
   deadline, and compute the [degree](poles.md)." The degree is
   computed in the sources. Replace the sentence with:

   > [Theorem 3 of the paper](https://arxiv.org/abs/2104.13073v3),
   > page 6, states the estimate for every finite set of nonnegative
   > matrices, and its proof takes the degree as one less than the
   > largest number of components of largest radius on a chain.
   > Theorem 3.6 of Zijm's thesis gives the estimate, the same degree
   > and one maximizing matrix for sets with independent rows. Above
   > base one the rounded width has the same order by
   > [adding one place](prior/README.md#rounding). Here the work is the
   > rounded machine at base one, arbitrary starts, the wiring at every
   > deadline and the [pole form of the degree](poles.md).

3. The paragraph on the 2025 paper. Present: "The annotation does not
   establish that the example satisfies our sign and row restrictions.
   Check the full statements, proofs and any corrections before drawing
   conclusions about priority." Replace with:

   > [The 2022 preprint](https://arxiv.org/abs/2209.00449v1), Theorem 5
   > and Corollary 6.1 on page 19, builds the example from a block with
   > entries sin θ, −sin θ and cos θ − 1. It is not a nonnegative
   > family and does not satisfy our sign and row restrictions. The
   > journal text and any corrections were not read.

4. The paragraph "Positive starts and rounding". Present: "allowing B
   outside the given family. Check the paper's definition of ∼ and
   construction of B before assigning a specific constant, entry or
   policy to that statement." Replace from "allowing" on with:

   > allowing B outside the given family, because that family need not
   > be closed under interchange of rows. In
   > [version 2](https://arxiv.org/abs/math/0606047v2), page 2, a ∼ b
   > means that each sequence is at most a constant times the other for
   > all large n. For a family closed under interchange of rows the
   > paper proves a member C whose powers dominate those of every
   > member (pages 3 and 11). For the maximum map the single matrix and
   > the two-sided bound are Theorem 3.6(b) and (c) of Zijm's thesis.

5. The end of "Comparison with matrix multiplication games". Present:
   "DESK-GROWTH still requires checking the original game paper, the
   finer growth literature and finite-horizon automata work." Replace
   with:

   > [The comparison with prior statements](prior/README.md) reads the
   > original game paper and the growth literature. It leaves four
   > clauses open.

   Now reads: "...reads the original game paper and the growth
   literature. Every clause is verified."

6. [stationary.md](../stationary.md). Present: "DESK-RESERVE still
   requires comparison with the original period-vector and
   stationary-size literature." Replace with:

   > The whole reserve is the primitive period vector of Björner and
   > Lovász (1992, Proposition 4.1), and the tree identity above is
   > Lemma 2.8 of Farrell and Levine (arXiv:1502.04690v3, page 7).
   > [The comparison with prior statements](prior/README.md) did not
   > find the cutoff at two or the two families. Four papers named
   > there were not read, so DESK-RESERVE stays open.

   Now reads: "Friedman 1990, Eriksson 1991, Kari 2003 and Chung 2005
   were read and state neither."

7. [review-handoff.md](../../../../docs/review-handoff.md), the row
   DESK-GROWTH. Present: "Kozyakin’s bibliography reports the
   polynomial factor in Bui’s work. Check the full texts, corrections
   and prior finite automata results." Replace with:

   > [The comparison with prior statements](../research/frame/growth/prior/README.md)
   > finds the unrounded law in Zijm's 1982 thesis (Theorem 3.6) and,
   > for every finite nonnegative set, in Bui's Theorem 3. Above base
   > one the rounded order follows from them. The rounded order at base
   > one was not found. Blondel and Nesterov 2009 state the equality
   > for independent rows. Zijm 1984 and Rothblum 1975 were read.
   > Rothblum and Whittle 1982 and the 2022 and 2025 journal texts
   > could not be read; the book claims no priority and relies on the
   > arXiv versions read.

8. The row DESK-RESERVE. Present: "Check the original literature on
   extremal primitive vectors for constant outdegree and the fractional
   ratio before asserting priority." Replace with:

   > [The comparison with prior statements](../research/frame/growth/prior/README.md)
   > identifies the whole reserve with the primitive period vector
   > (Björner and Lovász 1992, Proposition 4.1), its tree form with
   > Lemma 2.8 of Farrell and Levine, and the real optimum with the
   > principal ratio. The cutoff at two and the two families were not
   > found. Friedman 1990, Eriksson 1991, Kari 2003 and Chung 2005
   > were read and state neither.

[reserve.md](../reserve.md) ("It makes no claim about physical heat or
publication priority.") says no more than the sources support. Its
section on priority now ends with the result of this comparison. In
[review.tex](../review.tex) "Priority remains under review." now reads
"The comparison with prior statements finds the law without rounding in
Zijm's 1982 thesis and in Bui's Theorem 3. The rounded order at base
one was not found. No priority is claimed."

## What this does not establish

- That any part of either result is without precedent. The verdict
  "not found" is bounded by the sources and searches in the record.
- Which paper first stated that independent rows make the joint radius
  the largest radius of a member. The 2009 paper states it; earlier
  statements, such as Zijm's thesis, were not ranked by date.
- That the 1982 article on branching decision chains agrees with the
  thesis and the 1980 paper in form and date. It was not read, and no
  priority is claimed.
- That no correction changes a constant or an exponent in the journal
  texts of the 2022 and 2025 papers. Their arXiv versions were read and
  are the versions relied on.
- The rounding reduction as a formal proof. It is an argument of this
  note and is checked here on eight tables only. The Lean proofs do not
  use it and do not depend on any source.
- That the index of a matrix is the order of the pole of its resolvent.
  The equality of degree and index is taken from the thesis. Its
  identification with the pole order of `DeskPole.Order` was not taken
  from a source read here.
- Anything about the text of the two scans beyond the pages cited.
- Anything about the Lean proofs. Their statements were read and their
  names checked. They were not rebuilt.

## Reproduce

```sh
python3 research/frame/growth/prior/verify.py            # record, local statements, examples
python3 research/frame/growth/prior/verify.py --online   # refetch every file and compare
python3 -m pytest tests/test_growth_prior.py -q
```

The first two exit with status 0: no clause is open. They
exit with status 0 only when no clause is marked not verified.
