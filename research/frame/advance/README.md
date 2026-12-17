# The sealed dephasing lifetime against its primary source and later work

December 17, 2026. Every source below was fetched and read on that day.
Locations are `page:line` in the output of `pdftotext -layout` on the
fetched PDF, with pages counted by form feeds and lines counted through
the whole output. [sources.json](sources.json) holds the link, version,
SHA-256 and the relied-on lines for each file. [verify.py](verify.py)
checks that record, the local statements quoted here and the boundary
examples. [stress.py](stress.py) holds the numerical checks.

No obligation is discharged by this note. It supplies the comparison
that ADVANCE asks for and names what it leaves to an outside reader.

## Verdict

`Lifetime.sealed` answers the closing question of the primary source
with named qualifications.

1. The upper bound is proved in the model in which the source states its
   own upper bound: perfect unitaries of any size between layers of
   independent dephasing, no qubits added, any initial state of the box,
   any decoder. The Lean statement is wider. It allows every unital
   channel as a control and every channel as encoder and decoder.
2. The registered statement measures success by the Bell test. The
   source measures failure by closeness to a separable state. The first
   criterion is the weaker one for an upper bound, and an example below
   separates them. The proof never needed the test itself. It uses only
   the negative part of the partially transposed state. The new file
   [Kept.lean](Kept.lean) restates the ceiling with that quantity and
   checks with the standard three assumptions. On two qubits it is
   equivalent, up to a factor of eight, to distance from the separable
   states, which is the form the source uses.
3. The order `n / ln n` is proved for fixed flip chance and fixed target
   from a threshold size on. At `p = 0.1` and `delta = 0.4` the proof
   supplies the ceiling from `n = 2^24600` with constant `C = 9.5e4`,
   and the two constants differ by a factor `1.3e6`. The source's cubic
   time is explicit in `n`, `p` and the tolerance together. For every
   `n`, the strongest explicit ceiling in this repository is the linear
   one of `SealedMemory.sealed_memory`.
4. The lower bound uses the strategy the source calls obvious: a code
   together with a stock of qubits left in `|0>`. It holds for every
   `0 < p < 1/2` and uses one unitary on all `n` qubits per step. The
   source proves its lower bounds with one-qubit and two-qubit gates in
   parallel. A storage time of order `n / log n` in that gate set is
   asserted by the source without proof and is not proved here.
5. Section 7 of the source asks whether some procedure beats the obvious
   one. For fixed `p` and target and large `n` the answer here is no, up
   to a constant factor, in the source's upper-bound model and in every
   restriction of it.
6. The search below found no earlier or later statement of a sub-cubic
   upper bound for this model. A search can document what it found. It
   cannot certify that nobody else has done it.

## The primary statement

M. Ben-Or, D. Gottesman and A. Hassidim, *Quantum Refrigerator*,
[arXiv:1301.1995v1](https://arxiv.org/abs/1301.1995v1), 9 January 2013.
The abstract page lists this single version. The PDF read has SHA-256
`532fc4fe...2d14`.

| Where | Text |
|---|---|
| p. 2, 2:70 | "impossible even to store a single (unknown) qubit for more than O(n^3) time steps" (Theorem 1.1, the class whose limit is a diameter) |
| p. 4, 4:166-168 | "gates are perfect, but after each time step, each qubit undergoes a single-qubit channel"; "no memory or correlation between different qubits or different time steps" |
| p. 4, 4:174-176 | lower bounds allow "arbitrary single-qubit and two-qubit gates in parallel at each time step"; upper bounds "allow arbitrary many-qubit unitaries between the applications of noise" |
| p. 4, 4:178 | "the only control available to us is via unitary gates" |
| p. 5, 5:230 | "C(rho) = (1 - p) rho + p Z rho Z" (equation 6). Section 5 opens at 6:273 with the same channel, printed without the factor `p` |
| p. 6, 6:275-284 | Theorem 5.1: "There exists a constant pT, such that if p <= pT" a computation on `O(n^a)` qubits for `O(n^b)` time is possible when `a + b < 1`. The proof sets qubits aside: they "begin in the state |0>, so are unaffected by the dephasing channel" |
| p. 6, 6:293-299 | Theorem 5.2: "Begin with an EPR pair, with one qubit in a perfect reference system R and the other qubit stored in a noisy quantum computer". "For any p > 0", after `T = (ln 2) n^3 / (8 p (1-p) eps^2)` steps "any quantum circuit applied to the noisy system will still lead to a state which has distance (in the 2-norm) at most eps from a separable state with the reference system" |
| p. 13, 13:642-645 | "Certainly it is possible to store a single EPR pair for O(n/ log n) time using a good QECC, but we have only been able to show that the upper bound on the storage time is O(n^3). Can this upper bound be improved, or is there some storage procedure that is better than the obvious one?" |

The question is on p. 13 of the PDF. The `n / log n` storage time is an
assertion in that sentence. The paper gives no construction, gate set or
range of `p` for it.

## The checked statement

`research/frame/Lifetime.lean`, theorem `Lifetime.sealed`. Hypotheses:
`0 < p < 1/2` and `0 < delta < 1/2`. Conclusion: there are `c, C > 0`
and `N` such that for every `n >= N`

- some `t >= c n / ln n`, an encoder, controls and a decoder exist with
  every control unitary and final Bell-test chance at least
  `1/2 + delta`;
- every `t`, encoder, unital controls and decoder with final Bell-test
  chance at least `1/2 + delta` have `t <= C n / ln n`.

The constants are chosen before `n`, the encoder, the controls and the
decoder. The logarithm is natural. The definitions it unfolds to were
read in `monograph/checks/lean/ThieleBook`:

- the start is `(id (x) enc)` applied to `(|00> + |11>)/sqrt 2`, with
  `enc` any channel from one qubit to `n` qubits;
- one tick is the noise on all `n` box qubits followed by the control
  `Phi j`; a run is `t` ticks, and the reference qubit is untouched;
- the noise on a qubit multiplies its off-diagonal entries by `1 - 2p`,
  which is `(1 - p) rho + p Z rho Z`;
- the decoder is any channel from `n` qubits to one, and the test is the
  projector onto the starting pair.

## Clause by clause

| Clause | Source (v1) | Repository | Relation |
|---|---|---|---|
| Noise | `(1-p) rho + p Z rho Z` on each qubit after each time step, independent (4:166-168, 5:230) | the same channel on each of the `n` box qubits in each tick | same |
| Range of `p` | upper bound "For any p > 0" (6:296); computation needs `p <= pT` (6:275); no range given for the storage remark | `0 < p < 1/2` for both bounds | Lean omits `1/2 <= p < 1`. At `p = 1/2` one layer leaves no entanglement. For `p > 1/2` the layer is a layer with `1 - p` followed by `Z` on every qubit, which a control can absorb. That reduction is not in Lean |
| Controls in the upper bound | "arbitrary many-qubit unitaries between the applications of noise" (4:176) | any channel with `Phi(1) = 1` | repository is wider: unitaries, their mixtures, measuring and forgetting. Resets and corrections driven by a measured record are outside both |
| Controls in the lower bound | one-qubit and two-qubit gates in parallel per step (4:174) | one unitary on the whole box per tick, acting on a block of `O(log n)` qubits | repository is more generous. The gate set of the source's lower bounds is not met |
| Measurement and classical control | none: "it is not possible to measure error syndromes and perform corrections based on classical processing" (4:178) | none beyond unital maps | same exclusion |
| Qubits added during the run | none; the classification is of what is possible without them | none | same |
| Initial state of the box | qubits may be set aside in `|0>` at the start (6:284) | `enc` is arbitrary, so `|0...0>` padding is allowed. The lower bound uses it: `Attain.zeros` makes the whole reserve zeros | same |
| Reference | perfect qubit `R` holding half an EPR pair (6:293) | noiseless qubit holding half of `(|00> + |11>)/sqrt 2` | same |
| Decoder | "any quantum circuit applied to the noisy system" (6:298), "A perfect decoding map" (8:382) | any channel from the box to one qubit | repository is wider |
| Failure criterion | within `eps` in 2-norm of a state separable with `R` (6:299) | `Lifetime.sealed`: Bell-test chance below `1/2 + delta`. `Kept.sealed`: negative transposed trace below `delta` | see the next section |
| Dependence on parameters | explicit time `(ln 2) n^3 / (8 p (1-p) eps^2)` for all `n`, `p`, `eps` | `C` and `N` depend on `(p, delta)` and are fixed before `n` | repository's order statement is for fixed `p` and target. Parameters that move with `n` are outside it |
| Time | discrete steps | discrete ticks | same |

## The two criteria

The Bell-test hypothesis is the stronger hypothesis, so a ceiling stated
with it is the weaker ceiling.

- A returned pair within `eps` of a separable state in Hilbert-Schmidt
  norm passes the Bell test with chance at most `1/2 + eps`. Separable
  states score at most `1/2`, and the test projector has Hilbert-Schmidt
  norm one. So Theorem 5.2 implies a Bell-test ceiling of order `n^3`.
- The converse fails. Send the box half of a Bell pair through amplitude
  damping with `gamma = 0.85`. The partial transpose has an eigenvalue
  `-0.075`, so the state is at Hilbert-Schmidt distance at least `0.075`
  from every separable state. Yet `rho <= 1 (x) sigma` with
  `sigma = diag(1/2 + gamma/4, 1/2 - gamma/4)`, and this forces every
  channel on the box half to score at most `1/2` on the test. A ceiling
  that assumes a passing Bell test says nothing about such a memory.
  `stress.py` checks the inequality (slack `0.0189`) and the negativity.
- The proof of the ceiling uses the end test once, in `PairTest.stays`,
  to get `delta <= mass` at every earlier tick, where `mass` is the
  trace of the negative part of the partially transposed state.
  `Kept.sealed` takes that as the hypothesis for the returned pair
  under any decoder: if the returned pair still has `delta` of negative
  transposed trace then `t <= C n / ln n`, with the same `C` and
  threshold as `Lifetime.order`. The file follows `Joined.payment`,
  `Joined.ceiling` and `Lifetime.order` line by line with the changed
  hypothesis.
- On two qubits the negative transposed trace `N` and the distance to
  the separable states bound each other. `N` is at most the
  Hilbert-Schmidt distance. Mixing with the uniform state in proportion
  `4N/(1+4N)` gives a state with positive partial transpose, hence a
  separable one, within `8N` in trace norm. The second step uses the
  Peres-Horodecki criterion, a textbook fact that was not reread here.
  `stress.py` finds the ratio at most `4.6` on random states.

With that step, `Kept.sealed` gives the source's form: for fixed `p` and
`eps` and `n >= N`, after more than `C(p, eps/8) n / ln n` steps every
decoder returns a pair within `eps` in trace norm, and so in 2-norm, of
a state separable with the reference.

One remark on the source's own proof. Its chain (13)-(17) bounds the
2-norm distance between the state of all `n + 1` qubits and its fully
dephased version, and the last sentence carries the bound through "A
perfect decoding map" (8:382-385). The 2-norm can grow under a partial
trace: a perfect pair next to `n - 1` uniform qubits is within
`sqrt(3/4) 2^(-(n-1)/2)` of a product state. Read with the trace norm,
which Pinsker's inequality supplies and channels contract, the argument
closes. Separately, by our arithmetic (13) gives the constant
`p(1-p)/(2 ln 2)` in (14) in either norm, a quarter of the printed one,
and so a time four times the printed one. The order `n^3` is unaffected.
Both points are our reading and should be confirmed by a reader of the
source.

## Constants and the range of sizes

From the definitions in `Uniform.lean`, `Joined.lean` and
`Majority.lean`, in natural logarithms:

| `p` | `delta` | `c` | `C` | ceiling proved from | below the linear ceiling from |
|---|---|---|---|---|---|
| 0.1 | 0.4 | 0.0723 | 9.46e4 | `n = 2^24600` | `ln n = 28250` |
| 0.1 | 0.25 | 0.0723 | 2.42e5 | `n = 2^62940` | `ln n = 25700` |
| 0.25 | 0.25 | 0.0296 | 2.99e4 | `n = 2^16240` | `ln n = 16920` |
| 0.01 | 0.4 | 0.1180 | 1.33e7 | `n = 2^378800` | `ln n = 290300` |

The statement is an order of growth. For any box that could be built
the binding ceiling in this repository is the explicit linear one,
`(1-a) T (1 - h2(F)) <= a (n+1)` with `a = (1-2p)^2`. At equal
tolerance it is below the printed cubic time for every `n >= 2`. At
`n = 1` with `a > 1/2` and small `delta` the printed cubic time is the
smaller number. The lower bound starts early: at `p = 0.1` its threshold
is about `n = 200`.

`C` grows like `ln(1/p) / (p^2 delta^2)` as `p` falls, faster than the
`1/p` that a fixed physical time would need. The `n / ln n` ceiling
therefore has no continuous-time limit. The linear ceiling does: with
`p = r dt` its bound on `T dt` tends to `(n+1) / (4 r (1 - h2(F)))`.

## Later and earlier work

Nothing read contains an upper bound below `n^3` for this model. The
nearest statements come first.

| Paper, version read | Location | What it states | Bearing |
|---|---|---|---|
| Pastawski, Kay, Schuch, Cirac, [0904.4861v2](https://arxiv.org/abs/0904.4861v2), 21 Sep 2009 | 4:234-236 | "noise of certain forms (such as dephasing) allows for storage of ancillas, potentially yielding a linear survival time by error correcting without decoding" | A remark without proof, for a Hamiltonian model in continuous time, four years before the source. It is a guess at the achievable time. No upper bound for dephasing is given. The linear ceiling here bounds that guess from above. The `n / ln n` ceiling does not reach continuous time, as explained above |
| Müller-Hermes, Reeb, Wolf, [1310.2856v2](https://arxiv.org/abs/1310.2856v2), 20 Mar 2015 | 11:929, 13:1140, 14:1154 | Theorem V.1 is an upper bound "for depolarizing Liouvillians". Theorem V.2 gives positive unitary subdivision capacity "for any Liouvillian L with a pure fixed point" | Rates in continuous time. The positive result is the rate form of the set-aside qubits. No upper bound covers dephasing. The word "dephasing" does not occur |
| Müller-Hermes, Stilck França, Wolf, [1505.04678v2](https://arxiv.org/abs/1505.04678v2), 19 May 2015 | 18:1191, 18:1208 | Theorem 5.1: "Upper bound for doubly stochastic, primitive Liouvillians"; "similar in flavor to results by Ben-Or et al." | Dephasing has many fixed states and is outside the primitive class |
| Fawzi, Müller-Hermes, Shayeghi, [2202.00119v2](https://arxiv.org/abs/2202.00119v2), 14 Mar 2024 | 4:188, 4:219, 5:250-251 | Theorem 1: with any non-unitary qubit noise no circuit preserves a qubit "for more than an exponential number of time steps in its width", fresh qubits allowed. On the source: "impossible to store quantum information for more than a polynomial number of time steps, however again assuming no fresh ancilla qubits" | A different model with a much longer time. In a version of March 2024 it still reports the dephasing case as polynomial |
| Baumann, Stein, Linnhoff-Popien, [2610.26228v1](https://arxiv.org/abs/2610.26228v1), 19 Oct 2026 | 24:1667, 24:1670 | the source "classified the noise channels for computation without fresh ancillas: depolarizing-type noise permits only a logarithmic time, dephasing a polynomial time" | Depolarizing component required by its own theorem. Reports the dephasing case as polynomial, two months before this note |
| Nelson, Rajakumar, Gullans, [2510.08451v1](https://arxiv.org/abs/2510.08451v1), 9 Oct 2025 | 1:13 | "all Clifford circuits under interspersed depolarizing noise lose memory" | Depolarizing noise |
| Douglas, Mghirbi, [2611.29134v1](https://arxiv.org/abs/2611.29134v1), 22 Nov 2026 | 1:20, 10:537 | "depolarizing noise on every wire after every layer"; cites the source for limits "under depolarization without fresh resources" | Depolarizing noise with resets |
| Douglas, [2609.18267v1](https://arxiv.org/abs/2609.18267v1), 16 Sep 2026 | 1:16, 12:627 | closed repeated use of a channel with "no reset, discard, fresh ancilla or uncounted controller"; Proposition 7.2 treats full qubit dephasing | Asks how large a bath must be to imitate a channel. No storage time. Found by search; it does not cite the source |
| Bardet, Junge, LaRacuente, Rouzé, Stilck França, [1904.11043v2](https://arxiv.org/abs/1904.11043v2), 4 Jun 2021 | 12:883 | decoherence times and capacities of semigroups, with a section "The dephasing QMS" | Free evolution with no control between layers |

Twenty-five further files were fetched and searched for the words
"dephas", "fresh", "ancilla", "quantum memory" and "storage"; the counts
are in `sources.json`. They include the two papers the book cites for
the one-layer estimate, Wirth and Zhang (2007.13506v2) and Gao, Junge
and LaRacuente (1807.08838v1), three papers on reverse
hypercontractivity (1504.06143v2, 1804.10100v2, 2610.00242v1), and
citing papers from 2014 to 2026. None states a storage time for this
model. Yan, Du, Chen and Ma (2306.02836v2, lines 409-412) treat strictly
contractive unital noise and write that for dephasing and amplitude
damping "these noise models require further investigation".

### How the search was made

- Citing works of arXiv:1301.1995 as listed by three indices on the day:
  Semantic Scholar 39, INSPIRE 57, OpenAlex 55. Every title was read.
  The first two together name 55 arXiv papers; the ones whose titles
  concern memory, storage, fault tolerance without fresh qubits or
  entropy were fetched.
- Twelve queries on the arXiv listing search, among them "dephasing
  fresh ancilla", "dephasing fresh qubits", "quantum refrigerator fault
  tolerance", "reverse hypercontractivity quantum", "phase damping fault
  tolerance no reset", "measurement-free reset-free quantum memory" and
  "noisy reversible computation quantum". Five returned nothing.
- Five theses appear in the citation lists and were not read: Brooks
  (2013), Raeisi (2015), Müller-Hermes (2015), Rajakumar (2026) and
  Ghosh (2026).

### Hosts that refused

| Host | Response |
|---|---|
| scholar.google.com | HTTP 403 with its automated-query page. One request, no retry |
| dblp.org | HTTP 202 with a browser challenge page and no data. One request, no retry |
| api.semanticscholar.org | HTTP 429 on the second request. The citation list had been served by the first |

Crossref answered. It has no record for this preprint, and its free-text
search returned unrelated items. Journal pages behind publisher sites
were not requested. Conference talks,
lecture notes and work that does not cite the source or use the search
words are outside what this search could see.

## Stress tests

`python3 research/frame/advance/stress.py --full` (six minutes; without
the switch, twenty seconds). All figures are exact density-matrix
computations except where a search is named.

- **Majority protocol.** The construction of `Attain.finite`, run by
  brute force on up to nine box qubits, scores
  `(1 + (1-2q)^t)/2` with `q` the chance that a majority of a block of
  `l` flips. This meets the guarantee `1 - t q` of the Lean statement in
  all eighteen cases, for example `0.920616` against `0.916` at
  `p = 0.1`, `l = 3`, `t = 3`, `n = 7`.
- **Best protocol found for small boxes.** The Bell score is a positive
  quadratic form in the encoder and in each control, so replacing one of
  them by the polar part of its gradient never lowers it. Twelve random
  starts and the bare qubit, for `T = 1..8`. At `p = 0.1`: one and two
  box qubits give the bare qubit's `0.9000, 0.8200, 0.7560, ...`; three
  give `0.9720, 0.9145, 0.8504, 0.7910`; four give
  `0.9720, 0.9313, 0.8785, 0.8220`. A score of `0.75` lasts 3, 3, 4, 5
  steps against linear ceilings `18.8, 28.3, 37.7, 47.1`. No protocol
  found exceeds a proved ceiling. These are lower bounds on the optimum
  from a local search, so they cannot show the ceiling is tight.
- **One layer.** On 300 random entangled states for each of one, two and
  three box qubits a noise layer lowers the negative transposed trace by
  at least a fraction `0.2003, 0.2004, 0.1185` of it. On the sign code
  of length `l` the drop equals the majority failure chance and
  `-ln(drop)/coherence` is `3.32, 1.72, 1.37, 1.22` for
  `l = 1, 3, 5, 7`, the exponential trade that both bounds rest on.
- **Explicit ceilings.** At `p = 0.1` and score `0.9` the linear ceiling
  is `36.8, 338, 3351` steps for `n = 10, 100, 1000`; the printed cubic
  time at `eps = 0.4` is `6.0e3, 6.0e6, 6.0e9`.

Small cases cannot test an order of growth whose proved threshold is
`2^24600`. They test the definitions, the construction and the linear
ceiling.

## Replay and assumptions

On this day, in a clean checkout at commit `eade1c5`:

- `lake build ThieleBook.LastLayer` completed (8098 jobs). The upstream
  library reports two declarations using `sorry` in
  `QuantumInfo/Finite/Entropy/Relative.lean`.
- `python3 research/frame/check_two_budgets.py --synthesis` exited 0. It
  rebuilt 47 research modules and matched, for each named theorem, the
  report `depends on axioms: [propext, Classical.choice, Quot.sound]`.
  `Lifetime.lean` guards the same report for `Lifetime.sealed`. No
  theorem in the chain depends on `sorryAx`.
- `python3 research/frame/advance/verify.py --lean` compiles the 26
  modules `Kept.lean` imports and then the file, which guards the same
  report for `Kept.sealed` and `Kept.order`.

Reading the Lean statement for hidden restrictions found none in the
model: the controls are not assumed to commute with anything, the
decoder and encoder are arbitrary channels, the noise layer is the
standard one, and the constants are quantified before the size. The
restrictions are the ones named in the verdict: the Bell-test form, the
threshold size, the range `p < 1/2`, and fixed parameters.

## What this comparison establishes

- The primary statement, its model and its question, with version, page
  and line.
- That the Lean upper bound lives in the source's upper-bound model and
  a wider one, and improves `n^3` to `n / ln n` for fixed parameters and
  large `n`; and that the explicit linear ceiling improves it for every
  `n >= 2`.
- That the registered statement uses a weaker criterion than the source,
  and that the same proof gives the source's criterion (`Kept.lean`).
- That the lower bound is the source's obvious strategy in the generous
  gate set, for every `p < 1/2`.
- That three citation indices and the searches above show no competing
  bound, and that papers of 2024 and 2026 still report the dephasing
  case as polynomial.

## What it does not establish

- Priority. The search has the limits listed above.
- Correctness beyond the Lean kernel and our reading of the definitions.
  No person outside this project has checked that the formal statement
  says what this note says it does.
- A matching lower bound with one-qubit and two-qubit gates.
- Anything about small or moderate `n` beyond the linear ceiling, about
  `p` or the target varying with `n`, about continuous time, or about
  the gap between `c` and `C`.

## For an outside reader

1. Read Section 2, Theorem 5.2 and Section 7 of arXiv:1301.1995v1 and
   confirm the clause table.
2. Read the Lean statement of `Lifetime.sealed` and the definitions
   `run`, `tick`, `boxNoise`, `phase`, `pairs`, `targetRead` and
   `IsUnitary`, and confirm that they are the standard objects.
3. Confirm that negative transposed trace at least `delta` for the
   returned pair is an acceptable reading of "not close to separable",
   including the two-qubit step with factor eight.
4. Judge whether a statement with threshold `2^24600` and constant ratio
   `1.3e6` counts as improving the bound, or whether only the order
   claim should be made, and whether the linear ceiling should be the
   headline for finite sizes.
5. Judge whether a block-wide unitary per step is an acceptable
   reading of "the obvious one", or whether the lower bound needs to be
   redone with two-qubit gates and a threshold.
6. Check the remark on the 2-norm in the source's proof.
7. Search the places this note could not: Google Scholar, DBLP, the
   five theses, and talks or notes since 2013 by people working on
   fault tolerance without fresh qubits.
8. Go through the entropy and negativity budgets by hand:
   `Joined.payment`, `TwoBudgets.logarithmic` and `Uniform.one`.

## Reproduce

```
python3 research/frame/advance/verify.py            # record, local statements, examples
python3 research/frame/advance/verify.py --online   # refetch every quoted file
python3 research/frame/advance/verify.py --lean     # compile Kept.lean from its imports
python3 research/frame/advance/stress.py --full
python3 -m pytest tests/test_advance_sources.py -q
```

arXiv regenerates PDFs from time to time. The online check then reports
a changed SHA-256 for a file whose text is unchanged.
