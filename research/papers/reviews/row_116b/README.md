# Row 116b against the papers it names

Ledger row 116b says that a wipe on Turing's tape lets one square serve
round after round with no charge for two old symbols going to one, and
then gives the author's comparison with physics: a device that hands out
a newly settled bit every round and restores itself completely, with one
heat bath and work in place of the bit, is the promise of perpetual
motion of the second kind. Its evidence cell reads "cited (Bennett;
Wolf; Coiteux-Roy and Wolf; Wolpert; Bub after Szilard); the reading is
mine". This review fetched and read each text on December 17, 2026 and
matched every sentence of the row, the chapter sentences that carry the
same claims, and the Sources entries for these authors.
[The passage record](passages.json) holds each location with a fragment
of at most 110 characters and the SHA-256 of each file.

**Status on December 20, 2026.** The text proposed below is now in the book and the ledger, and `verify.py` exits with status 0 on the current text. The verdicts and the quoted "now" text record the book as read at the review's base commit.

The register's rule for this kind of evidence: "A citation needs the
passage, version and attribution. A belief must be identified as such."

The result in one paragraph. Every quotation the chapter prints is in
its source, word for word. Two things do not meet the rule as written.
The row's list of citations leaves out Turing's paper, on which its
first and third sentences rest. The Sources entry for Wolpert quotes two
sentences that exist only in the third arXiv version of the paper, dated
August 5, 2025, and names no version; versions 1 and 2 do not hold them.
The comparison with physics is the author's own step. It is marked as
his in every place it is printed. It names the machine and does not
assert that it is impossible, and it leaves out most of the hypotheses
under which [the single-bath note](../../../frame/one_bath.md) proves
the impossibility. Nothing here closes the obligation.

## What was read

| Source | Version read | SHA-256 | Extent |
|---|---|---|---|
| A. M. Turing, On computable numbers, Proc. London Math. Soc. (2) 42, pp. 230–265 | [scan of the journal pages](https://github.com/kylehg/church-turing/blob/0cbb0a49636612ad8efd71d41677ef19fb9b2cf1/reading/on-computable-numbers-with-an-application-to-the-entscheidungsproblem.pdf) at a fixed revision, 36 PDF pages, uncorrected text layer | `a126650c315e998ba96ea8248a60bde0afe60fec3e810acfc2b6c70d3b0e9f36` | pp. 231–234: the paragraphs on erasure and the first example table; whole text layer searched for erase, charge, price, energy, cost, heat and work |
| Charles H. Bennett, The thermodynamics of computation: a review, Int. J. Theor. Phys. 21(12), 1982, pp. 905–940 | [scan of the journal article](https://fab.cba.mit.edu/classes/862.22/notes/computation/Bennett-1982.pdf) in a course archive at MIT, 36 PDF pages, uncorrected text layer | `265b3bb546fb083d698ea95fa3ff13c41ac378285160fcd62abbf6d86b696b50` | abstract (pp. 905–906), Figure 1 caption (p. 909), opening of section 4 (p. 922), the demon on pp. 927–929, the fuel passage on pp. 934–936; whole text layer searched for perpetual, second kind, second law, fuel, Szilard, Turing and demon |
| Stefan Wolf, Second Thoughts on the Second Law | [arXiv 1810.05276v1](https://arxiv.org/pdf/1810.05276v1), October 11, 2018, the only arXiv version, 14 pages | `8bb9ab201b0fe0ad281b6548c45898e6c28377c82efd592a41b345031098466f` | pp. 4–6 and the Kelvin paragraph on p. 10; whole text searched |
| Xavier Coiteux-Roy and Stefan Wolf, Key Agreement and Oblivious Transfer from Free-Energy Limitations | [arXiv 2206.01501v1](https://arxiv.org/pdf/2206.01501v1), June 3, 2022, the only arXiv version, 31 pages | `498956aa1e97f8b7232757325ead01e61cf7e6209f866956acf0ec2af99a7b1a` | the paragraphs cited on pp. 7–9 and 12; whole text searched |
| David H. Wolpert, The stochastic thermodynamics of computation | [arXiv 1905.05669v3](https://arxiv.org/pdf/1905.05669v3), August 5, 2025, 115 pages | `d767b1ed02eb05e8be64864e4b4ac46aa244f951cdcbc4787111253008d6e75f` | the paragraphs cited on pp. 44 and 71, with the opening of section XI; whole text searched |
| the same | [arXiv 1905.05669v1](https://arxiv.org/pdf/1905.05669v1), May 14, 2019, 111 pages | `65349b006fe71c5c883164da323b985ac84865491cf4ae3120723267fb4699d2` | the same paragraphs on pp. 44 and 71; whole text searched for demon, miracle, exactly analogous and full cycle |
| the same | [arXiv 1905.05669v2](https://arxiv.org/pdf/1905.05669v2), February 17, 2023, 113 pages | `4754187de84404c290208afd4d72de7c8623ebc9ab2f251af292444452a1cd47` | as for version 1 |
| Jeffrey Bub, Maxwell's Demon and the Thermodynamics of Computation | [arXiv quant-ph/0203017v1](https://arxiv.org/pdf/quant-ph/0203017v1), March 5, 2002, the only arXiv version, 13 pages; the preprint of the 2001 article | `1569fa8ec7ade8ccc8abaa86b687eff52554c75fa13a381869baeaa096292255` | abstract, pp. 2–3, the passages cited on pp. 8–10; whole text searched |
| Leo Szilard, On the decrease of entropy in a thermodynamic system by the intervention of intelligent beings, Behavioral Science 9(4), 1964, pp. 301–310 | [the 1964 English translation](https://fab.cba.mit.edu/classes/862.22/notes/computation/Szilard-1929.pdf) by Rapoport and Knoller, in the same archive at MIT, 10 PDF pages, uncorrected text layer | `505853f00a1c458ef90105b6f18278917d968d5720895b2c9f3ae477871dee34` | the opening on pp. 301–302 and the first example on p. 303; whole text layer searched |
| [ch23_wiping.v](../../../../monograph/checks/ch23_wiping.v) and [one_bath.md](../../../frame/one_bath.md) | this repository, read in place | | both in full; the proof file compiled with Coq 8.18.0 in a scratch directory, five results closed under the global context |

Page numbers for the three arXiv authors are those of the arXiv files.
Fragments from the three scans are given as the text layer prints them.

Published versions that were **not read**:

| Version | What happened |
|---|---|
| Wolpert, Journal of Physics A 52, 193001, [doi 10.1088/1751-8121/ab0850](https://doi.org/10.1088/1751-8121/ab0850) | The publisher answered the request for the PDF with HTTP 403 and a browser challenge page. The Crossref record gives volume 52, issue 19 and the date April 8, 2019, which is before all three arXiv versions. |
| Wolf, in Lecture Notes in Computer Science 11011, [Springer](https://link.springer.com/book/10.1007/978-3-319-98355-4) | The page of the volume was reached; the chapter's text was not fetched. The book says it read the arXiv text. |
| Bub, Studies in History and Philosophy of Modern Physics 32(4), pp. 569–579, [doi 10.1016/S1355-2198(01)00023-5](https://doi.org/10.1016/S1355-2198(01)00023-5) | The DOI led to a redirect page with no text. |
| Szilard, Zeitschrift für Physik 53, pp. 840–856, [doi 10.1007/BF01341281](https://doi.org/10.1007/BF01341281), the German original | The publisher returned its article page in place of the PDF. The 1964 translation was read; its editors say Szilard approved its publication. |

Other requests that did not return a text: the Springer address for the
PDF of Bennett's article (HTTP 200 with the article page; the journal
pages were read in the scan), `library.ucsd.edu` (HTTP 503),
`api.crossref.org` for the 1964 translation (HTTP 429, not repeated),
two addresses at `sns.ias.edu` and one at `sites.pitt.edu` for Szilard
(HTTP 404). A second scan of Bennett's article, 36 page images with no
text layer and SHA-256 `5fb35f5b…d2e539`, was served by `sites.pitt.edu`,
by a Georgia Tech address and by the Internet Archive; it was not used
for the fragments. An earlier pass recorded HTTP 403 for the arXiv files
(see `docs/review-handoff.md`); on this date arXiv returned all of them.

## What the sources say

* **Turing.** The machine "erases the scanned symbol" (p. 231). Only the
  rough notes "will be liable to erasure" (p. 232). "E" means "the
  scanned symbol is erased" (p. 233). Place-keeping letters "are erased
  when we have finished with them" (p. 234). No instruction carries a
  cost. The words charge, price and energy are not in the text layer;
  cost appears only in a footnote on p. 249 about the ink of printed
  symbols.
* **Bennett.** Erasing the record of one measurement "to make room for
  the next" is the step that "prevents the demon from breaking the
  second law" (abstract, p. 906). The Figure 1 caption (p. 909) says
  "typical Turing machines, like other computers, often throw away
  information about their past". The demon's memory must be restored "to a standard
  state in preparation for the next measurement", a many-to-one mapping
  that needs an entropy increase elsewhere (p. 927); all the work gained
  "must be converted into heat again" (p. 929). "A tape containing N
  zeros would similarly serve as a fuel to do NkT ln 2 of useful work as
  it randomized itself", and erasing a random tape "would require an
  input of energy equal to the fuel value of the blank tape it produced"
  (p. 935). The words perpetual motion are not in the paper.
* **Wolf.** "The initial 0-string is the demon's resource" (p. 5). The
  tape "is assumed to be finite — there would be infinite 'work value'
  on it otherwise" (p. 6). Logical reversibility implies, by counting, a
  statement like Kelvin's: "A single heat bath alone has no work value"
  (p. 10).
* **Coiteux-Roy and Wolf.** n kT ln 2 of free energy can be extracted
  "by randomizing n blank bits", so "the all-0 string can be used as a
  proxy for free-energy" (p. 7). Definition 1 (p. 8) is a logically
  reversible machine with "an initially blank free-energy tape".
  Definition 2 measures consumption by the distance to "the last cell
  with a 1". A count bounds the erased bits by the blank tape used
  (pp. 9 and 12).
* **Wolpert.** In all three versions (p. 44): the demon was understood
  when "a full cycle" was considered, "in which the demon's memory gets
  reinitialized after each iteration", and a cyclic device has every
  variable "reinitialized by the end of each run". In version 3 only
  (p. 71): the supposed benefits of finite time reversible deterministic
  computation "are exactly analogous to the supposed thermodynamic
  benefits of running a Maxwell's demon"; "in just a single run of your
  system, you can have your thermodynamic miracle", but "as soon as you
  try to use the system more than once, to complete a full cycle, the
  miracle vaporizes." In versions 1 and 2 the paragraph ends "As it
  turns out, there are some thermodynamic advantages" and the words
  miracle and exactly analogous occur nowhere.
* **Bub.** He quotes Szilard's objective, "to find the conditions which
  apparently allow the construction of a perpetual-motion machine of the
  second kind, if one permits an intelligent being to intervene", and
  says the way to think about it is "whether a mechanical demon
  incorporating a computer could work as a perpetual motion machine"
  (p. 2). The cost of "at least k log 2 per bit" at the measurement "was
  first proposed by Szilard and elaborated by Brillouin" (p. 3).
* **Szilard**, in translation. The same objective (p. 301). The machine
  "in the long run could lift a weight at the expense of the heat
  content of a reservoir" (p. 302). The example has "an infinitely large
  heat reservoir of a given temperature T", a gas of "a single
  molecule", and a procedure that "can be repeated as many times as
  desired" (p. 303).

## The row, sentence by sentence

| | Sentence | Verdict | Where |
|---|---|---|---|
| s1 | On Turing's tape a wipe lets the same square serve another round. | supported with qualification | Turing pp. 231, 233, 234. The rounds are the book's game; `a_wipe_clears_every_round` in the proof file. Turing describes no rounds. |
| s2 | Count only the squares used and that beats setting aside a fresh blank each time. | supported | The book's own count: `a_wipe_clears_every_round`, `n_bits_take_n_blank_bits`, `a_swap_clears_it`. No source is claimed. |
| s3 | His move rule puts no charge on two old symbols going to one. | supported with qualification | A statement of absence. Turing p. 233 for the instruction; the search of the text layer; p. 249 for the one use of cost. Bennett p. 909 says Turing machines throw information away this way. |
| s4 | Here is the comparison I draw with physics. | supported | Marks what follows as the author's. |
| s5 | Imagine a device that hands out a newly settled bit every round and puts itself completely back as it was, with every supply restored. | supported with qualification | The author's construction. Parts in Bennett p. 927, Wolpert p. 44, Coiteux-Roy and Wolf pp. 8, 9 and 12. The row does not say the incoming bit is arbitrary; "completely" must cover the joint state (h8 below). |
| s6 | Put one heat bath at its disposal and substitute useful work for that bit. | supported with qualification | The exchange rate is Bennett p. 935, Wolf pp. 5–6, Coiteux-Roy and Wolf p. 7; in each the blank bit is used up. The substitution in this device is the author's. |
| s7 | That is the promise of perpetual motion of the second kind | supported with qualification | The name: Szilard pp. 301–302, quoted by Bub p. 2; one reservoir and repetition, Szilard p. 303. The sentence names the machine; it does not assert impossibility. |
| e1 | cited (Bennett; Wolf; Coiteux-Roy and Wolf; Wolpert; Bub after Szilard); | **not supported as written** | All five were read and carry what the chapter takes from them. Turing's paper, on which s1 and s3 rest, is not in the list. |
| e2 | the reading is mine | supported | Marked in the row, in the book's ledger line and in the chapter. |

## The book, sentence by sentence

| | Where | Sentence | Verdict | Where in the sources |
|---|---|---|---|---|
| B1 | Chapter 23 | Count the squares used and Turing's rule can keep using its original square. | supported | Turing p. 231; proof file |
| B2 | Chapter 23 | The swaps need that working square and one spare per round. | supported | proof file |
| B3 | Chapter 23 | From inside Turing's rules I can write blank without a line for replenishing those spares. | supported with qualification | absence, as s3 |
| B4 | Chapter 23 | My picture for that comes from a heat engine. | supported | marks the comparison as the author's |
| B5 | Chapter 23 | Imagine taking heat from a single bath, turning it all into work and bringing the engine right back to its start, ready to do the same thing again. | supported with qualification | the author's picture; Szilard pp. 302–303; hypotheses below |
| B6 | Chapter 23 | Physicists call that imagined engine a perpetual motion machine of the second kind. | supported with qualification | Szilard pp. 301–302, Bub p. 2. No source read states the definition in the chapter's words. |
| B7 | Chapter 23 | In my tape picture a settled square plays the part of the work drawn off. | supported with qualification | marked as the author's; Bennett p. 935, Coiteux-Roy and Wolf p. 7 |
| B8 | Chapter 23 | A tape instruction on paper doesn't drive an engine. | supported | the author's limit; agrees with the single-bath note |
| B9 | Chapter 23 | Charles Bennett wrote in 1982 that erasing a random tape takes energy "equal to the fuel value of the blank tape it produced." | supported | Bennett p. 935, exact |
| B10 | Chapter 23 | Stefan Wolf made the tape finite in his model so that the supply of blanks couldn't arrive with an infinite work value. | supported with qualification | Wolf p. 6; "supply of blanks" is the book's gloss; preprint read |
| B11 | Chapter 23 | With Xavier Coiteux-Roy he put a meter on a separate "free-energy tape." | supported with qualification | Definitions 1 and 2, p. 8; "meter" is the book's word; preprint read |
| B12 | Chapter 23 | In a 2025 revision of his 2019 review, David Wolpert compared a finite-time reversible computation prepared for a single run with Maxwell's demon. | supported with qualification | p. 71 of arXiv version 3 only |
| B13 | Chapter 23 | The demon is the little sorting agent whose memory has to be ready again for the next load. | supported | Wolpert p. 44, all versions; Bennett pp. 906, 927 |
| B14 | Chapter 23 | Jeffrey Bub, following Leo Szilard, put a computer inside that would-be engine. | supported with qualification | Bub p. 2; preprint read |
| B15 | Chapter 23 | The question I wanted to ask of Turing's own tape was what it could keep doing every round if writing a fresh blank were free. | supported | marked as the author's question |
| B16 | Ledger line 116b in the book | the row, as printed in `monograph.tex` | **not supported as written** | as e1 |
| B17 | Chapter sources table | Turing (1936) kept the figures his clerk printed and gave it separate squares for rough work. | supported | Turing pp. 232, 234 |
| B18 | Chapter sources table | Bennett (1982), Wolf (2018), and Coiteux-Roy and Wolf (2022) treat a supply of blank tape as a resource. | supported | Bennett p. 935, Wolf p. 5, Coiteux-Roy and Wolf p. 7 |
| B19 | Chapter sources table | Wolpert (2019, in its 2025 revision) distinguishes a cost on one run from repeating the job. | supported with qualification | the cyclic device of p. 44 in the 2019 text; the sharp sentence is in the 2025 version |
| B20 | Sources, Bennett | The demon taken apart one step at a time, with the cost moved from the look to the wipe. | supported | pp. 906, 927–929 |
| B21 | Sources, Bennett | Read in full. On pp. 934–935, a tape full of zeros as a fuel, and erasing a random tape as costing "the fuel value of the blank tape it produced." | supported with qualification | pages and quotation match; "Read in full" is the author's statement, and this review read the pages listed above |
| B22 | Sources, Bub | Bub describes the earlier argument of Szilard and Brillouin, which puts an entropy cost of at least k ln 2 per bit at the measurement. | supported with qualification | p. 3 of the preprint, written k log 2 |
| B23 | Sources, Bub | Compare Bennett's account above, where the demon still owes a blank memory for the next round. | supported | Bennett pp. 927, 929 |
| B24 | Sources, Szilard | The one-molecule engine. | supported with qualification | p. 303 of the 1964 translation; the German original was not obtained |
| B25 | Sources, Coiteux-Roy and Wolf | Read in the arXiv text, pp. 8–14. Definition 1 (p. 8) is a logically reversible Turing machine with an "initially blank free-energy tape" among its tapes, and Definition 2 measures what a run consumes by how far along that tape its last 1 sits. | supported with qualification | p. 8; no version named, one exists |
| B26 | Sources, Wolf | Read in the arXiv text. On p. 6 the tape of the universal machine "is assumed to be finite," since there would be infinite work value on it otherwise. | supported with qualification | p. 6; no version named, one exists |
| B27 | Sources, Wolpert | Read in the arXiv text, searched whole, with pp. 7, 10, 23 and 71 read. On p. 71 the benefits of reversible computing are "exactly analogous …": there for a single run, and "as soon as … the miracle vaporizes." | **not supported as written** | both quotations are exact, on p. 71 of version 3 only; the entry is dated 2019 and names no version |
| B28 | Sources, Turing | Section 1 has the figures of the answer and the rough notes, "It will only be these rough notes which will be liable to erasure." | supported | p. 232, exact |

The table gives the sentences in plain form. `passages.json` holds the
exact TeX of each. Bub's account of Brillouin in an earlier chapter and
the other Wolpert entries in Sources belong to other rows and were left
alone.

## Where the sources stop and the reading begins

The sources give four things. Blank tape has a work value (Bennett,
Wolf, Coiteux-Roy and Wolf). Typical Turing machines throw information
away, and such a step needs an entropy increase elsewhere (Bennett).
The memory must be restored before the next run, and the gain of a
single run goes when the cycle is closed (Bennett, Wolpert). The machine
that lifts a weight in the long run from the heat of one reservoir is
called perpetual motion of the second kind (Szilard, quoted by Bub).

In the pages read, and in a search of each text for the words perpetual
and second kind, no source says that the erase instruction of Turing's
1936 table, or a device that hands out a settled bit every round and
restores itself, is such a machine. Wolpert's own section on Turing
machines was not read. Putting the uncharged wipe, the restored device,
the single bath and the work together under Szilard's name is the
author's step.

It is marked as his in each place it is printed. The words "perpetual
motion" occur on two lines of `monograph.tex`: the chapter paragraph,
which has "My picture for that comes from a heat engine" before it and
"In my tape picture" after it, and the ledger line, which has "Here is
the comparison I draw with physics" before it and "the reading is mine"
in its evidence cell. The chapter's table of sources and the Sources
entries describe the papers and do not print the reading. The validator
fails if the words appear on any other line or on a line without one of
these marks.

## The physics claim against the single-bath proof

The row's last sentence gives a name. It does not say the device cannot
exist, so no missing hypothesis makes it false. A reader who takes it as
the theorem needs what `one_bath.md` assumes. Against that list:

| | The proof assumes | In the row |
|---|---|---|
| h1 | a finite engine including its controls | partly: "a device" |
| h2 | a work receiver | left out |
| h3 | a finite Gibbs bath at positive temperature | partly: "one heat bath"; equilibrium and temperature are not stated |
| h4 | the bath starts independent of engine and receiver | left out |
| h5 | the whole step is doubly stochastic | left out. This is the premise that the dynamics keep the even spread. |
| h6 | the engine returns to its starting marginal | stated, and more: "puts itself completely back as it was" |
| h7 | the same energy levels at the endpoints, mean energy conserved, no other work source | partly: "with every supply restored" covers the last |
| h8 | engine and receiver start independent, or their correlation is counted | partly: only if "every supply" is read to include the correlation |
| h9 | the receiver's entropy does not increase | left out; the row says "useful" |
| h10 | the statement is about means | left out |
| h11 | one fresh square fixes no heat or work value | stated: the row calls the exchange a substitution |

On h8 the note gives a three-bit example, which the validator replays
with exact fractions: the engine's own distribution comes back, the
receiver's entropy is unchanged, and the receiver still gains (ln 2)/5
on average, paid for by 0.3819 nats of correlation between engine and
receiver. So "completely back as it was" has to mean the joint state.
The chapter's version (B5) states the single bath, the work and the
restored engine, and leaves out the same hypotheses.

No replacement is proposed for these sentences, because nothing in them
is false as written. If the row is ever to state the impossibility, it
needs h2, h4, h5, h9 and h10 in words.

## Proposed text

Proof-map row, now:

> | 116b | 23 | On Turing's tape a wipe lets the same square serve another round. Count only the squares used and that beats setting aside a fresh blank each time. His move rule puts no charge on two old symbols going to one. Here is the comparison I draw with physics. Imagine a device that hands out a newly settled bit every round and puts itself completely back as it was, with every supply restored. Put one heat bath at its disposal and substitute useful work for that bit. That is the promise of perpetual motion of the second kind | cited (Bennett; Wolf; Coiteux-Roy and Wolf; Wolpert; Bub after Szilard); the reading is mine |  |  | no proof needed |

Proposed:

> | 116b | 23 | On Turing's tape a wipe lets the same square serve another round. Count only the squares used and that beats setting aside a fresh blank each time. His move rule puts no charge on two old symbols going to one. Here is the comparison I draw with physics. Imagine a device that hands out a newly settled bit every round and puts itself completely back as it was, with every supply restored. Put one heat bath at its disposal and substitute useful work for that bit. That is the promise of perpetual motion of the second kind | cited (Turing; Bennett; Wolf; Coiteux-Roy and Wolf; Wolpert; Bub after Szilard); the reading is mine |  |  | no proof needed |

Ledger line in `monograph/monograph.tex` (B16), now:

```
116b.\enspace On Turing's tape a wipe lets the same square serve another round. Count only the squares used and that beats setting aside a fresh blank each time. His move rule puts no charge on two old symbols going to one. Here is the comparison I draw with physics. Imagine a device that hands out a newly settled bit every round and puts itself completely back as it was, with every supply restored. Put one heat bath at its disposal and substitute useful work for that bit. That is the promise of perpetual motion of the second kind & cited (Bennett; Wolf; Coiteux-Roy and Wolf; Wolpert; Bub after Szilard); the reading is mine & 23 \\
```

Proposed:

```
116b.\enspace On Turing's tape a wipe lets the same square serve another round. Count only the squares used and that beats setting aside a fresh blank each time. His move rule puts no charge on two old symbols going to one. Here is the comparison I draw with physics. Imagine a device that hands out a newly settled bit every round and puts itself completely back as it was, with every supply restored. Put one heat bath at its disposal and substitute useful work for that bit. That is the promise of perpetual motion of the second kind & cited (Turing; Bennett; Wolf; Coiteux-Roy and Wolf; Wolpert; Bub after Szilard); the reading is mine & 23 \\
```

Sources entry for Wolpert (2019) (B27), now:

```
Read in the arXiv text, searched whole, with pp.~7, 10, 23 and 71 read. On p.~71 the benefits of reversible computing are ``exactly analogous to the supposed thermodynamic benefits of running a Maxwell's demon'': there for a single run, and ``as soon as you try to use the system more than once, to complete a full cycle, the miracle vaporizes.''
```

Proposed:

```
Read in the arXiv text, version 3 of August 5, 2025, searched whole, with pp.~7, 10, 23 and 71 read. On p.~71 of that version the supposed benefits of finite-time reversible computing are ``exactly analogous to the supposed thermodynamic benefits of running a Maxwell's demon'': there for a single run, and ``as soon as you try to use the system more than once, to complete a full cycle, the miracle vaporizes.'' Versions 1 and 2 lack both sentences, and the journal's text wasn't read.
```

The proposed entry says the journal's text was not read. That is true of
this review. The author should keep the clause only if it is true of his
own reading as well.

No chapter sentence needs a replacement. B12 stays true once the Sources
entry names the version it rests on.

## Recheck

Run `python research/papers/reviews/row_116b/verify.py`. It checks the
record against the links, digests, locations and key words pinned in the
script, rebuilds each recorded row from its sentences, compares row 116b
in the ledger with the two recorded rows, looks for each book sentence
in its reviewed or proposed form and raises an error for any other
wording, checks that the proof file and the single-bath note still say
what was read in them, checks that the comparison is printed only beside
a mark of authorship, and replays the three-bit example. With `--online`
it also fetches the nine files and compares the SHA-256, each fragment
at its page, and the searches recorded as finding nothing. arXiv
rebuilds its PDF files from source at times; a digest that differs while
the fragments are still found would mean a rebuilt file, and the script
reports it as a difference to be read again.
`tests/test_row_116b_review.py` holds the passing case and the changes
that must fail.

The command exits with status 0 only when neither the row nor the book
prints a clause the sources do not settle. Otherwise it lists them and
exits with status 2. At the base read, commit 5d2fdd5, it lists e1, B16
and B27. With the proposed row, ledger line and Sources entry in place
it lists none; that was checked on a scratch copy of the files, where
the same tests also pass.

## What stays unverified

* The four published versions in the table above. A clause that rests on
  a preprint or the translation is marked "supported with qualification"
  for that reason. Reading the journal text of Wolpert's article would
  settle whether the two quoted sentences were ever in it.
* Szilard's German text. The row cites Szilard through Bub, and Bub's
  quotation agrees with the translation word for word.
* The author's statements about his own reading ("Read in full",
  "pp. 7, 10, 23 and 71 read") are his to confirm.
* Whether the comparison should be made at all is a judgement for the
  reviewer of the row. This review settles only what the sources say and
  how the reading is marked.
