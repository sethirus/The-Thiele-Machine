# Do the cited theorems say what T24 and spec:hard say?

Ledger row T24 and Proposition spec:hard both rest on two papers. This
review reads the papers and matches each clause of the two claims, and of
the passage both editions share, to a located statement. It was read on
December 17, 2026. The record is [passages.json](passages.json), and
[verify.py](verify.py) checks it against the current wording of the claims.

**Status on December 20, 2026.** Every proposal below is now in the book, the specification, the ledger and the visit note, and `verify.py` exits with status 0 on the current text. The verdicts and the quoted text record them as read at the review's base commit. The verdicts and the quoted "now" text record the book as read at the review's base commit.

## What was read

**Chan, Lauria, Nordström and Vinyals, full version.**
[arXiv:2305.19104v1](https://arxiv.org/abs/2305.19104v1), submitted
30 May 2023, 58 pages, SHA-256
`726b55b353a1d115c24cf0a1b278ddaa7bb4c4144bc79dfc1da7c95d2aa11a49`.
Its first footnote calls it the full-length version of the FOCS 2015 paper.
Sections 1 to 3 were read in full, with Theorem 7.1, the Main Lemma 7.3 and
its proof, the statements of Theorems 8.1 and 9.1, Lemma 5.4 and the
reference list. The gadget lemmas of Section 7 and the product proofs of
Sections 8 and 9 were not checked line by line.

**The same authors, conference extended abstract.** The
[author copy](https://github.com/jakobnordstrom/jakobnordstrom.github.io/blob/b8be2afde42d62fa19bf9f42dceb68463e06ac00/docs/publications/HardnessApproximationPSPACE_FOCS.pdf)
at a fixed revision of Jakob Nordström's site, 20 pages, SHA-256
`32db6ce0feaf5197bcc8c5972ec38e86d56e13f109a80056376279421c514334`.
This is the digest already pinned in `research/frame/check_tree_stocks.py`.
Sections I to III were read for the definitions and Theorems 3, 5 and 6.
It has no numbered lemmas and leaves the proofs to the full version
(pages 4 and 7).

**Gilbert, Lengauer and Tarjan (1980).** Not read.
[The journal page](https://doi.org/10.1137/0209038) answered HTTP 403, as did the ACM
page of the STOC 1979 version and the Princeton record. OpenAlex lists the
article as closed with no repository copy, and the Internet Archive has no
item under the title. Everything this review says about the 1980 theorem
is what Chan et al. say about it. No statement here is taken from the 1980
text or from memory of it.

**Demaine and Liu (2017), in part.**
[arXiv:1707.06343v1](https://arxiv.org/abs/1707.06343v1), SHA-256
`c2d6e4c70f21ce8065e1483404ff28e6d54efc033a3a93dc9dd2102a3520fe44`.
Pages 1 to 5 and the opening of Section 4 were read for one question only:
under which move rules a later paper restates the 1980 reduction. The book
does not cite it.

The numbering differs between the two texts of Chan et al.

| Statement | Full version | Conference paper |
|---|---|---|
| Reversible pebbling is PSPACE-complete | Theorem 3.2, page 9 | Theorem 3, page 8 |
| Price of trees and pyramids | Theorem 3.3, page 9 | Theorem 4, page 8 |
| Gap of any fixed K, both games | Theorem 3.4, page 13 | Theorem 5, page 12 |
| The two graph products | Theorem 3.5, page 13 | Theorem 6, page 12 |

## The two games are the same game

In Section 2.3 of the full version a pebble goes on a vertex when all its
predecessors hold pebbles and there is no sliding move. A reversible removal
needs the same predecessors. A standard removal needs nothing. Space is the
largest number of pebbles on the graph at one time. The price of a graph
with one sink is the least space of a play from the empty graph to the sink
alone. A *visiting* play ends with a pebble on the vertex and perhaps
others. A *persistent* play ends with that vertex alone. "Reversibly
pebbled in space s" in Theorem 3.2 means persistent.

The specification's game (spec:projection, spec:anygraph) has a free row
of sources that are permanently held. A source of the paper is a place
just above that row. With that reading spec:anygraph (iii) says the game
without marks is the reversible game, and the game with unlimited marks is
the black game without sliding. Fan-in and the number of sinks do not
change. `verify.py` calibrates its rules against Lemma 5.4 for paths of up
to eight vertices and Theorem 3.3 for trees and pyramids of height one to
three.

## Clause by clause

Each entry names the passages in [passages.json](passages.json). "Argued
in the repository" marks a step that neither paper states.

<!-- table:start -->
| Clause | Begins | Verdict | Passages |
|---|---|---|---|
| L-T24 T24.1 | `Give me a dependency graph and` … | supported | chan-arxiv-v1:thm-3.2, chan-arxiv-v1:space |
| L-T24 T24.2 | `Can I reach the target without` … | supported with qualification | chan-arxiv-v1:visiting, chan-arxiv-v1:persistent, chan-arxiv-v1:reversible-removal, chan-arxiv-v1:lemma-5.4 |
| L-T24 T24.3 | `For arbitrary graphs this decision problem` … | supported with qualification | chan-arxiv-v1:thm-3.2, chan-arxiv-v1:thm-3.4-a, chan-arxiv-v1:thm-3.4-b, chan-arxiv-v1:one-spare, chan-arxiv-v1:chain, chan-arxiv-v1:thm-7.1, chan-arxiv-v1:thm-8.1 |
| L-T24 T24.4 | `That means polynomial working memory suffices,` … | supported with qualification | chan-arxiv-v1:qbf, chan-arxiv-v1:thm-3.2-detail |
| L-T24 T24.5 | `The ordinary game, in which removing` … | supported with qualification | chan-arxiv-v1:glt-intro-a, chan-arxiv-v1:glt-intro-b, chan-arxiv-v1:standard-reach, chan-arxiv-v1:thm-3.4-b, chan-arxiv-v1:iterate, chan-arxiv-v1:result-3, chan-arxiv-v1:rules, chan-arxiv-v1:path-two, demaine-liu-arxiv-v1:slide, demaine-liu-arxiv-v1:slide-all, demaine-liu-arxiv-v1:restated |
| L-T24 T24.kind | `cited (Chan, Lauria, Nordström and Vinyals,` … | supported with qualification | chan-arxiv-v1:thm-3.2, chan-arxiv-v1:ref-glt |
| L-T24 T24.checks | `ch22_wide.py, research/frame/check_visit_reduction.py` … | supported with qualification | argued in the repository |
| L-T24 T24.note-1 | `Padding allows arbitrary fan-in.` … | supported | argued in the repository |
| L-T24 T24.note-2 | `The two-unit gap preserves fan-in two.` … | supported | chan-arxiv-v1:thm-3.4-a, chan-arxiv-v1:thm-3.4-b, chan-arxiv-v1:thm-3.5, chan-arxiv-v1:one-spare |
| L-T24 T24.note-3 | `[Both transfers](../../research/frame/visit_reduction.md) use cited hardness results` … | supported with qualification | chan-arxiv-v1:version, chan-focs-author-copy:deferred |
| X:thiele_machine_math_spec:spec:hard hard.kind | `\begin{proposition}[Deciding it for every graph]\label{spec:hard} \kind{cited}` … | supported with qualification | chan-arxiv-v1:thm-3.2 |
| X:thiele_machine_math_spec:spec:hard hard.1 | `Given a graph of fan-in two` … | supported with qualification | chan-arxiv-v1:thm-3.2, chan-arxiv-v1:result-2, chan-arxiv-v1:price, chan-arxiv-v1:persistent, chan-arxiv-v1:space, chan-arxiv-v1:scope, chan-arxiv-v1:thm-3.3, chan-focs-author-copy:thm-3, chan-focs-author-copy:scope, chan-focs-author-copy:rules, chan-focs-author-copy:persistent |
| X:thiele_machine_math_spec:spec:hard hard.2 | `and PSPACE-complete to decide whether $S$` … | supported with qualification | chan-arxiv-v1:glt-intro-a, chan-arxiv-v1:glt-intro-b, chan-arxiv-v1:thm-3.4-a, chan-arxiv-v1:thm-3.4-b, chan-arxiv-v1:iterate, chan-arxiv-v1:thm-9.1, chan-arxiv-v1:standard-reach, chan-arxiv-v1:rules, chan-arxiv-v1:path-two, demaine-liu-arxiv-v1:slide |
| X:thiele_machine_math_spec:spec:hard hard.3 | `For a given $S$, $M$ and` … | supported | argued in the repository |
| X:thiele_machine_math_spec:spec:hard hard.4 | `The game with no marks is` … | supported with qualification | chan-arxiv-v1:thm-3.2, chan-arxiv-v1:thm-3.2-detail, chan-arxiv-v1:qbf |
| visit_decision visit.1 | `\paragraph{Just visit, or leave it alone?}` … | supported | chan-arxiv-v1:lemma-5.4, chan-arxiv-v1:visiting |
| visit_decision visit.2 | `One extra penny \emph{always} suffices. Stop` … | supported | chan-arxiv-v1:one-spare, chan-arxiv-v1:chain |
| visit_decision visit.3 | `How hard can a visit be?` … | supported | chan-arxiv-v1:thm-3.4-a, chan-arxiv-v1:thm-3.4-b |
| visit_decision visit.4 | `Telling those cases apart is PSPACE-hard` … | supported with qualification | chan-focs-author-copy:thm-5-a, chan-focs-author-copy:thm-5-b, chan-focs-author-copy:thm-6, chan-focs-author-copy:deferred, chan-arxiv-v1:thm-3.4-a, chan-arxiv-v1:iterate, chan-arxiv-v1:thm-3.5, chan-arxiv-v1:thm-8.1 |
| visit_decision visit.5 | `Ask whether $S$ can visit. In` … | supported | chan-arxiv-v1:one-spare |
| visit_decision visit.6 | `Without the two-input restriction there's a` … | supported | argued in the repository |
| visit_decision visit.7 | `For $S\ge2$ add $S-2$ sources and` … | supported with qualification | argued in the repository |
| visit_decision visit.8 | `Conversely, just before its first placement` … | supported | argued in the repository |
| visit_decision visit.9 | `Cap $S$ at the original board` … | supported with qualification | argued in the repository |
| visit_decision visit.10 | `Zero never suffices. One suffices exactly` … | supported | argued in the repository |
| visit_decision visit.11 | `In the ordinary game free lifts` … | supported | chan-arxiv-v1:standard-reach |
| visit_decision visit.12 | `Why does polynomial memory suffice? On` … | supported | argued in the repository |
| book.difficulty | `Give each place at most two` … | supported with qualification | chan-arxiv-v1:thm-3.2, chan-arxiv-v1:thm-3.2-detail, chan-arxiv-v1:qbf |
| book.memory | `The decision problem itself fits in` … | supported | chan-arxiv-v1:thm-3.2 |
| book.formula | `A quick general formula for the` … | supported with qualification | chan-arxiv-v1:thm-3.2 |
| book.search | `On one given finite graph you` … | supported | argued in the repository |
| book.obstacle | `Ask only whether you can leave` … | supported with qualification | chan-arxiv-v1:thm-3.2, chan-arxiv-v1:qbf |
| book.summary | `Chan, Lauria, Nordstr\"om and Vinyals (2015)` … | supported with qualification | chan-arxiv-v1:scope, chan-arxiv-v1:thm-3.2, chan-arxiv-v1:glt-intro-a, chan-arxiv-v1:glt-intro-b |
| book.credit | `Gilbert, Lengauer and Tarjan proved a` … | supported with qualification | chan-arxiv-v1:glt-intro-a, chan-arxiv-v1:glt-intro-b, chan-arxiv-v1:thm-3.2 |
| sources.chan | `Proceedings of the 56th IEEE Symposium` … | supported with qualification | chan-arxiv-v1:version, chan-arxiv-v1:thm-3.2, chan-arxiv-v1:visiting, chan-arxiv-v1:persistent, chan-arxiv-v1:thm-3.4-a, chan-focs-author-copy:thm-3, chan-focs-author-copy:thm-5-a |
| sources.chan-glt | `the introduction, for Gilbert, Lengauer and` … | supported | chan-arxiv-v1:glt-intro-a, chan-arxiv-v1:glt-intro-b |
| sources.glt | `\noindent John R. Gilbert, Thomas Lengauer` … | supported | chan-arxiv-v1:ref-glt |
<!-- table:end -->

## What a referee would raise

1. **T24 asks for a visit. Theorem 3.2 decides a clean finish.** The row is
   therefore not a statement of either paper. The bridge is sound in both
   forms. Theorem 3.4 with K = 2 and the bound "persistent ≤ visiting + 1"
   (page 10) give hardness of a visit with fan-in two and one sink. Theorem
   3.2 with the padding reduction gives it with fan-in S − 1.
   `VisitReduction.lean` states both with the paper's rules: `Play G s {r}`
   is a persistent play in space s and `visit` is a visiting one. The Lean
   file was read. It was not compiled here, because the machine had no Lean
   toolchain.
2. **Completeness needs a memory bound, and the paper writes none.** Both
   texts assert "PSPACE-complete" and prove hardness. The bound in the book
   is the halving argument at the end of `visit_decision.tex`. It is
   correct: depth n, O(n) bits a level, and the stock may be capped at the
   number of places.
3. **The ordinary game is known at one remove.** Chan et al. report the 1980
   theorem on pages 2 and 3 for "a DAG G and a positive integer s". That
   sentence names no fan-in bound and no sink count. The form with fan-in two
   and one sink is the standard half of their Theorem 3.4 at K = 1, where no
   product is applied and the 1980 reduction is taken as given. So "as they
   cite it" in spec:hard is accurate only if "they" are Chan et al. and the
   place is Theorem 3.4.
4. **The sliding rule was not settled.** Chan et al. have no sliding move
   (a path costs two pebbles in their standard game, page 3) and the
   specification says "without sliding". Demaine and Liu restate
   the 1980 reduction in a game that has one. The two conventions give
   different prices: one edge costs two pennies without sliding and one
   with it. Whether the 1980 paper itself allows sliding, and how its
   theorem passes to the game without it, could not be checked without the
   1980 text. The claim rests on Chan et al.'s Theorem 3.4, which is stated
   for their own rules.
5. **Theorem numbers are cited without an edition.** spec:hard says
   "Theorem 3.2", the full-version number. The shared passage says
   "Theorem 5 of their 2015 conference paper", the conference number. The
   Sources entry says only "the arXiv text", gives no version, omits the
   one-sink hypothesis from its summary of Theorem 3.2, and does not list
   Theorem 3.4.
6. **"Sources" means two things.** The padding paragraph adds "S − 2
   sources" and fills them with pennies. In the specification a source is
   free and permanently held. The argument is right for places with no
   inputs.
7. **Two labels say "cited" for mixed content.** T24's hardness is cited
   and its bridge and memory bound are shown. spec:hard's first sentence is
   cited and its last two are argued.
8. **Smaller points.** The chapter summary says Chan et al. studied
   "arbitrary dependency graphs". They keep to bounded fan-in and one sink
   throughout (page 1), which is the stronger hardness statement. "The
   reduction we just used" in the closing section is the paper's reduction,
   cited and not carried out in the book. That P versus PSPACE is open is
   common knowledge and comes from neither source.

One citation outside the two claims uses the same paper.
`research/papers/room_time_erasure.tex` cites "FOCS (2015), 466–485,
Lemma 5.5". The conference paper has no Lemma 5.5. The lemma is on page 22
of the full version.

## The two arguments spec:hard adds

*A finite search decides a given S, M and T.* A play is a walk among pairs
of a board and a count of marks spent. There are at most 2^N (M + 1) pairs.
Listing the pairs reachable in t ticks for t up to T decides whether a play
exists. The sentence is correct as worded.

*A polynomial-time rule for the fewest pennies would put PSPACE in P.* At
budget zero the rule returns the reversible price. Comparing it with S
decides the problem of Theorem 3.2. Every problem in PSPACE reduces to that
problem in polynomial time through quantified Boolean formulas (Section
2.1 cites Stockmeyer and Meyer). Only hardness is used. The sentence does
not say whether the pennies must leave the sink alone or reach it. It holds
for both, by Theorem 3.2 in the first case and Theorem 3.4 with K = 2 in
the second.

## Proposed wording

`passages.json` carries a `proposed` text beside each clause that should
change. `verify.py` accepts a clause in its reviewed wording or its
proposed one and rejects anything else, so adopting a proposal keeps the
review valid and any other edit ends it. The proposals are for
T24.kind, T24.note-3, hard.kind, hard.1, hard.2, visit.4, visit.7,
visit.9, book.obstacle, book.summary and sources.chan.

## Limits

The hardness proofs were matched by statement, hypotheses and outline, not
line by line. The 1980 paper was not read. The finite cases in `verify.py`
illustrate the rules and the bridge on small graphs. They prove nothing
about hardness.

## Recheck

Run `python research/papers/reviews/pebbling_hardness/verify.py` for the
offline check: the structure of the record, the clause tables against the
current text of row T24, spec:hard, the shared passage, the book sentences
and the Sources entries, the pinned Lean file and test, this table, and the
finite cases. Add `--online` to refetch the three files that were read and
compare their digests and the fragment on each recorded page. Use
`--pdf chan-arxiv-v1=PATH` to check a local copy instead. The tests are in
`tests/test_pebbling_hardness_review.py`.
