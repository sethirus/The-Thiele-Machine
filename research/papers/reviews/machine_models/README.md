# Row 3a against the papers it names

Ledger row 3a says that register machines, Church's lambda calculus and
Turing's tape compute the same partial functions when working room is
unbounded, and credits Shepherdson and Sturgis (1963) and Turing (1937).
This review read the texts on December 17, 2026 and matched each sentence
of the row. [The passage record](passages.json) holds every location with
a short identifying fragment and the SHA-256 of each file.

**Status on December 20, 2026.** The text proposed below is now in the book and the ledger, and `verify.py` exits with status 0 on the current text. The verdicts and the quoted "now" text record the book as read at the review's base commit.

The result in one paragraph. Turing's 1937 paper was read in full and it
proves less than the row credits to it: it treats only functions that
have a value at every number. The paper by Shepherdson and Sturgis was
read later the same day in a scan at Carnegie Mellon. It proves that its
register machines, and through them Turing machines, compute every
partial recursive function and never stop where the function has no
value. It outlines the converse and proves it nowhere, and it sets
questions of economy aside, so it supports the attribution for partial
functions of numbers and says nothing about equal time or storage. The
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
| J. C. Shepherdson and H. E. Sturgis, Computability of recursive functions, J. ACM 10(2), April 1963, pp. 217–255 | [scan in a Carnegie Mellon course archive](https://www.cs.cmu.edu/~15455/resources/ShepherdsonSturgis1963.pdf), 39 PDF pages, with an uncorrected text layer | pp. 217–223 and 235 in full; the other pages searched for the words time, storage and economy |

The 1963 paper: on the first attempt the ACM Digital Library answered
the request for [its PDF](https://doi.org/10.1145/321160.321170) with
HTTP 403 and a browser challenge page, Semantic Scholar's file host
returned an empty HTTP 202, and CORE and zbMATH Open held no full text.
The author then supplied the address of the scan at Carnegie Mellon, and
the paper was read there. The Crossref record confirms title, authors,
volume, issue, pages and date. The scan's text layer is uncorrected
character recognition, so the record gives each fragment as that layer
prints it, spacing and misread letters included.

## What the 1963 paper proves

* p. 219, section 2: the unlimited register machine has "a denumerable
  sequence of registers", each holding any natural number, and the
  instructions P(n), D(n), O(n), C(m,n), J[E1] and J(m)[E1].
* pp. 221–223, section 3: every partial recursive function is
  computable by that machine, and where the function is undefined "the
  machine will not stop" (p. 222). Page 223 ends: "This completes the
  proof that all partial recursive functions are computable by the URM."
* p. 235, result 9.1: every partial recursive function is computable by
  a Turing machine in the same sense, stopping with the answer where
  there is one and not stopping where the function is undefined. The
  sentence after it gives the same for a machine with the two marks 0
  and 1.
* p. 217, section 1: the converse, that every function computable by a
  finite, discrete, deterministic device with unlimited storage is
  partial recursive, is called "relatively straightforward" and
  outlined. The paper does not prove it.
* p. 218: "we do not discuss questions of economy in programming". A
  search of the whole text layer for time, storage and economy found no
  comparison of running time or working room between the machines.

So the paper carries one direction for both kinds of machine and an
outline of the other. It makes no claim that the machines need the same
time or room.

The copies of the three older papers are scans kept in public
repositories at fixed revisions. The digests in the record identify the
exact files. The 1937 scan has no text layer, so its fragments were
typed from the page images and the online check can compare only the
file digest for that source.

## The row, sentence by sentence

| Part | Text of the row | Verdict | Where |
|---|---|---|---|
| c1 | A register holds a whole number. | supported with qualification | A definition. `MM.v` lines 23–27 and 51: registers hold natural numbers. The 1963 paper's registers hold "any natural number" (p. 219). |
| c2 | A register machine operates on such numbers. | supported with qualification | `MM.v` lines 23–27: increment, and decrement with a branch on zero. The 1963 paper's machine has more instructions (p. 219) and reduces them to this kind later in the paper; that reduction was not read line by line. |
| c3 | Alonzo Church gave rules for computing by substituting expressions, called lambda calculus. | supported with qualification | Church 1936, p. 347: operations defined by substitution, a finite sequence of which is a conversion. His footnote on p. 346 credits λ-definability jointly to himself and Kleene. Turing 1937, p. 153, writes of Church's calculus. |
| c4 | With unbounded working room these models and Turing's tape compute the same partial functions: they can return the same answer on each input where an answer is due and can run forever on the others | supported with qualification | `Models_Equivalent.v` lines 23–31: one theorem, a cycle of implications through Turing machines, register machines and the lambda-term model, for a relation between inputs and one output. An input may have no output. The statement was read. The build is the one described in [machines.md](../../../frame/record_sources/machines.md) and was not repeated. Neither historical paper named in the row states the result in this form. |
| e1 | no proof needed; | supported with qualification | True of a cited result. The clause on unanswered inputs is absent from the 1937 paper and needs its own source. |
| e2 | Shepherdson and Sturgis proved it for machines with registers, | supported with qualification | They prove that register machines and Turing machines compute every partial recursive function (pp. 221–223 and 235). The converse is outlined on p. 217, not proved. |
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

## The row as printed

Claim and kind are as they were. The evidence cell is now:

> no proof needed for the cited part; Turing, in 1937, proved the match
> with Church's lambda calculus for functions that have a value at every
> number, using Kleene's 1936 result for one direction and leaving the
> check of his machine informal (p. 161); Shepherdson and Sturgis showed
> that machines with registers, and through them Turing's machines,
> compute every partial recursive function and never stop where it has
> no value (1963, pp. 221–223 and 235), and outlined the converse as
> straightforward (p. 217); both in Sources. The form with unanswered
> inputs is the three-model comparison in
> research/frame/record_sources/machines.md

`passages.json` holds this row under `rows.replacement` with its
SHA-256, and the row first reviewed under `rows.reviewed`. `verify.py`
accepts the ledger when row 3a equals either recorded row and fails on
any other text. Every clause of the printed row is settled by a passage
that was read.

## Sentences in the book

| | Where | Sentence | Verdict |
|---|---|---|---|
| B1 | Chapter 1 | Register programs and Turing machines can be translated into one another to compute the same number functions. | supported with qualification: holds for the register model of the formal comparison; the 1963 paper proves that both machines compute every partial recursive function and outlines the converse |
| B2 | Chapter 1 | Turing sketched that match in the appendix to his 1936 paper. | **not supported as written**: the sentence before it includes inputs on which neither machine answers, and the appendix treats only sequences every figure of which is defined |
| B3 | Sources, Shepherdson and Sturgis | Machines with registers instead of a tape compute the same things Turing's machine does. | supported with qualification: both machines compute every partial recursive function (pp. 223 and 235); that neither computes more is outlined on p. 217; the paper compares neither time nor room (p. 218) |
| B4 | Sources, Turing (1937) | Turing gives the machine tables. On p. 161 he explains what he leaves informal. | supported: tables on pp. 155–161, the remark on p. 161 |
| B5 | Chapter 24 | Its agreement with a Turing machine is about the answer for each input, including which inputs never give an answer. | supported with qualification: true of the formal comparison; Church 1936 and Turing 1937 compare functions with a value at every argument |
| B6 | Sources, Turing (1936–1937) | The appendix compares this way of specifying a calculation with Church's. | supported: pp. 263–265 |

Proposed text for B2:

> Turing sketched the match in the appendix to his 1936 paper and gave
> the machine tables in 1937, both times for rules that give an answer at
> every number. Neither paper treats an input on which no answer comes.

## What this review does not cover

The proofs in the 1963 paper were read as statements with their
surrounding argument. They were not checked line by line. Sections 4 to
8 and 10, which reduce the instruction set and treat machines with
bounded registers, were searched for three words and otherwise not
read. The review settles what the paper says. It adds no proof of the
converse the paper only outlines; the book's own statement with
unanswered inputs rests on the machine-checked comparison named in the
row.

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
commit eade1c5, it printed e2 and e3. With the first replacement row,
before the 1963 paper was read, it printed r3. With the row now printed
it prints none.
