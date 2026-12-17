# Row 3a against the papers it names

Ledger row 3a says that register machines, Church's lambda calculus and
Turing's tape compute the same partial functions when working room is
unbounded, and credits Shepherdson and Sturgis (1963) and Turing (1937).
This review read the texts on December 17, 2026 and matched each sentence
of the row. [The passage record](passages.json) holds every location with
a short identifying fragment and the SHA-256 of each file.

The result in one paragraph. Turing's 1937 paper was read in full and it
proves less than the row credits to it: it treats only functions that
have a value at every number. The paper by Shepherdson and Sturgis could
not be obtained, so the clause that credits them is unverified. The
mathematical statement itself, with inputs that give no answer, is the
statement of a machine-checked theorem that was read at a fixed revision.

## What was read

| Source | Version read | Extent |
|---|---|---|
| A. M. Turing, Computability and λ-definability, J. Symbolic Logic 2(4), December 1937, pp. 153–163 | [JSTOR scan](https://github.com/kylehg/church-turing/blob/0cbb0a49636612ad8efd71d41677ef19fb9b2cf1/reading/computability-and-lambda-definability.pdf), cover sheet dated March 19, 2007, 12 PDF pages, page images only | all eleven journal pages, read as images |
| A. M. Turing, On computable numbers, Proc. London Math. Soc. (2) 42, pp. 230–265 | [scan with a text layer](https://github.com/kylehg/church-turing/blob/0cbb0a49636612ad8efd71d41677ef19fb9b2cf1/reading/on-computable-numbers-with-an-application-to-the-entscheidungsproblem.pdf), 36 PDF pages | pp. 230–231 and the appendix, pp. 263–265 |
| Alonzo Church, An unsolvable problem of elementary number theory, Amer. J. Math. 58(2), April 1936, pp. 345–363 | [JSTOR scan with a text layer](https://github.com/smallyunet/valuable-paper-backup/blob/1ca213cab149a7c892248c4c508ebda29de8fd55/%5BAuthor%5D%20A.lonzo.Church/An%20Unsolvable%20Problem%20of%20Elementary%20Number%20Theory.pdf), 20 PDF pages | pp. 345–348 and 355 |
| Coq Library of Undecidability Proofs | [revision 8880e198](https://github.com/uds-psl/coq-library-undecidability/tree/8880e198bdc44cba1bd901f1fee701a95fc440ae/theories): `Synthetic/Models_Equivalent.v`, `MinskyMachines/MM.v`, `TM/TM.v`, `L/L.v` | the statements at the lines in the record; nothing was built |
| B. Jack Copeland, The Church-Turing Thesis, Stanford Encyclopedia of Philosophy | [Spring 2024 archive edition](https://plato.stanford.edu/archives/spr2024/entries/church-turing/) | section 4.1; a secondary source |
| J. C. Shepherdson and H. E. Sturgis, Computability of recursive functions, J. ACM 10(2), April 1963, pp. 217–255 | none | **not read** |

The 1963 paper: the ACM Digital Library answered the request for
[its PDF](https://doi.org/10.1145/321160.321170) with HTTP 403 and a
browser challenge page. Semantic Scholar's file host returned an empty
HTTP 202. CORE and zbMATH Open hold no full text and no review. Two web
searches found only the publisher's copy. The Crossref record confirms
title, authors, volume, issue, pages and date, and nothing else. No
theorem number or page from that paper appears anywhere in this review.

The copies of the three older papers are scans kept in public
repositories at fixed revisions. The digests in the record identify the
exact files. The 1937 scan has no text layer, so its fragments were
typed from the page images and the online check can compare only the
file digest for that source.

## The row, sentence by sentence

| Part | Text of the row | Verdict | Where |
|---|---|---|---|
| c1 | A register holds a whole number. | supported with qualification | A definition. `MM.v` lines 23–27 and 51: registers hold natural numbers. The 1963 paper's own definition was not read. |
| c2 | A register machine operates on such numbers. | supported with qualification | `MM.v` lines 23–27: increment, and decrement with a branch on zero. The 1963 paper's instruction set was not read. |
| c3 | Alonzo Church gave rules for computing by substituting expressions, called lambda calculus. | supported with qualification | Church 1936, p. 347: operations defined by substitution, a finite sequence of which is a conversion. His footnote on p. 346 credits λ-definability jointly to himself and Kleene. Turing 1937, p. 153, writes of Church's calculus. |
| c4 | With unbounded working room these models and Turing's tape compute the same partial functions: they can return the same answer on each input where an answer is due and can run forever on the others | supported with qualification | `Models_Equivalent.v` lines 23–31: one theorem, a cycle of implications through Turing machines, register machines and the lambda-term model, for a relation between inputs and one output. An input may have no output. The statement was read. The build is the one described in [machines.md](../../../frame/record_sources/machines.md) and was not repeated. Neither historical paper named in the row states the result in this form. |
| e1 | no proof needed; | supported with qualification | True of a cited result. The clause on unanswered inputs is absent from the 1937 paper and needs its own source. |
| e2 | Shepherdson and Sturgis proved it for machines with registers, | **not verified** | The paper was not read. Copeland, section 4.1, lists register machines with this citation among the formalisms that pick out the same class of functions. That is a secondary report. |
| e3 | and Turing, in 1937, for Church's lambda calculus, | **not supported as written** | See the next section. |
| e4 | both in Sources | supported | Both entries are in the book's Sources for Chapter 1. |

## What Turing's 1937 paper proves

* p. 153, first paragraph: the aim is to show that his computable
  functions are identical with Church's λ-definable functions and with
  the general recursive functions. He proves that every λ-definable
  function is computable and that every computable function is general
  recursive.
* p. 153, same paragraph and footnote 4: the third side, that every
  general recursive function is λ-definable, is taken from a proof
  already available, Kleene's paper in the Duke Mathematical Journal 2
  (1936).
* pp. 154–155: a function is λ-definable when a formula applied to the
  numeral for n converts to the numeral for f(n). The functions are
  those of the natural numbers taking natural numbers as values. Every
  argument has a value.
* p. 160, section 4: a function is computable when a machine prints
  f(0) ones, a zero, f(1) ones, a zero, and so on. If one value never
  came, no later value could be read off. `verify.py` illustrates this
  in `convention()`.
* p. 161: after the machine table he writes that no formal proof is
  attempted that the machine has the properties claimed for it.
* p. 161, section 5: every computable function of the natural numbers
  taking natural numbers as values is general recursive.

No page of the paper speaks of a function that lacks a value at some
argument, or of an input on which a computation gives no answer. The
1936 appendix (pp. 263–265, dated 28 August 1936) gives the equivalence
in outline for sequences every figure of which is produced. Church 1936,
p. 348, also takes a function to have a value for every positive integer.

So the row's evidence cell is wrong on three counts for the 1937 paper:
the paper covers total functions and the row says partial; one of the
three implications is Kleene's; and the machine's correctness is argued
informally by Turing's own statement.

## Proposed row

Claim and kind stay as they are. The evidence cell becomes:

> no proof needed for the cited part; Turing, in 1937, proved the match
> with Church's lambda calculus for functions that have a value at every
> number, using Kleene's 1936 result for one direction and leaving the
> check of his machine informal (p. 161); Shepherdson and Sturgis are
> cited for machines with registers; both in Sources. The form with
> unanswered inputs is the three-model comparison in
> research/frame/record_sources/machines.md

`passages.json` holds the full replacement row under `rows.replacement`
with its SHA-256. `verify.py` accepts the ledger when row 3a equals
either recorded row and fails on any other text. In the replacement the
clause about Shepherdson and Sturgis (r3) still reads **not verified**:
it says only that the paper is cited.

## Sentences in the book

| | Where | Sentence | Verdict |
|---|---|---|---|
| B1 | Chapter 1 | Register programs and Turing machines can be translated into one another to compute the same number functions. | supported with qualification: holds for the register model of the formal comparison; the 1963 paper was not read |
| B2 | Chapter 1 | Turing sketched that match in the appendix to his 1936 paper. | **not supported as written**: the sentence before it includes inputs on which neither machine answers, and the appendix treats only sequences every figure of which is defined |
| B3 | Sources, Shepherdson and Sturgis | Machines with registers instead of a tape compute the same things Turing's machine does. | **not verified**: paper not read |
| B4 | Sources, Turing (1937) | Turing gives the machine tables. On p. 161 he explains what he leaves informal. | supported: tables on pp. 155–161, the remark on p. 161 |
| B5 | Chapter 24 | Its agreement with a Turing machine is about the answer for each input, including which inputs never give an answer. | supported with qualification: true of the formal comparison; Church 1936 and Turing 1937 compare functions with a value at every argument |
| B6 | Sources, Turing (1936–1937) | The appendix compares this way of specifying a calculation with Church's. | supported: pp. 263–265 |

Proposed text for B2:

> Turing sketched the match in the appendix to his 1936 paper and gave
> the machine tables in 1937, both times for rules that give an answer at
> every number. Neither paper treats an input on which no answer comes.

## What remains open

The obligation cannot close on this review alone. Someone with access to
the ACM text must read the 1963 paper and record the theorem that its
register machines compute exactly the partial recursive functions, the
passage that relates them to Turing machines, and the definition of the
machine and its instructions. Until then clauses e2 (or r3) and B3 rest
on a secondary source, and the validator prints them as unsettled.

## Recheck

Run `python research/papers/reviews/machine_models/verify.py`. It checks
the record against the links, digests, locations and key words pinned in
the script, rebuilds each recorded row from its parts, compares row 3a
in the ledger with the two recorded rows, and looks for each book
sentence. With `--online` it also fetches every file that was read and
compares the SHA-256 and, where the file has text, each fragment at its
page or line. `tests/test_machine_models_review.py` holds the passing
case and the changes that must fail.

The command exits with status 0 only when every clause of the row the
ledger prints is settled. While a clause is unverified or unsupported it
prints the open clauses and exits with status 2, so a replay that
requires success cannot close the obligation early. At the base read,
commit eade1c5, it prints e2 and e3. With the proposed row in place it
prints r3, and it keeps doing so until the 1963 paper has been read and
this record updated.
