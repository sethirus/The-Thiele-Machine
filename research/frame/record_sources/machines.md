# What stays true and what a program can tell

The review of `spec:computes-credits` covers the four attributions
in that remark. [The replay](machines.py) uses [these source records](machines.json).
The checks also bear on the history in P27, 3a and 116b.

## Three different starting points for P27

* [Euclid in Heath's translation, book I](https://github.com/PerseusDL/canonical-greekLit/blob/a0ba24d352ce6fdd1c356ae1e6fdce3bf31221d0/data/tlg1799/tlg001/tlg1799.tlg001.perseus-eng2.xml#L121)
  defines a point by absence of parts. Postulate 1 allows a line
  between two points. Definition 1 alone gives no action. The source
  check also locates postulate 5, common notions 1 and 4 and the
  superposition in proposition 4. At lines 252–254 the XML number
  is 7 and the printed heading is 4.
* [Abbott, section 20](https://github.com/GITenberg/Flatland--A-Romance-of-Many-Dimensions--Illustrated-_201/blob/37e64e10eda139f087c447de0fbae8eae0529889/201.txt#L3488)
  has the Square speak to the King. The Sphere says the King takes
  the words for his own. The King does receive a message. What he
  lacks is the distinction between two possible origins.
* [Hegel, chapter 1, §134](https://github.com/theding0x/red-vault/blob/36edc65a13961bea55506a7e74c842cb15291196/reference/archive/hegel/works/hl/hlbeing.md#L61)
  puts the quoted sentence in the section on becoming. The next
  sentences discuss the difference as well as the unity of being and
  nothing. The transcription matches the attribution to the web text.
  It does not independently authenticate the printed translation.

The line checks locate these passages, including the heading and
paragraph number for Hegel. I read the sentence at line 63 separately.
The use of a transition rule and an observer who may confuse two
histories belongs to the book. These sources supply no such theorem.

## Stability and the two possible answers

[Chandy and Lamport, p. 64](https://github.com/papers-we-love/papers-we-love/blob/17d2a55e256274004544529f562a5d98c18085b7/distributed_systems/distributed-snapshots-determining-global-states-of-distributed-systems.pdf)
require the implication from a true predicate at a state to the same
predicate at every reachable state. Their requirement applies at every
state. Our question can have a fixed answer here and still change elsewhere.

For a set Q of states let Y(Q) consist of the starts whose entire future
lies in Q, counting the start itself. By transitivity Y(Q) is stable.
It lies inside Q by reflexivity. Any stable subset of Q lies inside Y(Q).
The starts at which the answer is kept are precisely Y(Q) and Y(the
complement of Q) together. The same proof works with branching. In a
graph with arrows a to b and b to c, and c fixed, take Q={a,c}. Here
the answer stays yes from c, even though Q itself is unstable.

Mutual reachability is an equivalence relation by reflexivity and
transitivity. Its classes are the maximal mutually reachable sets,
the strongly connected components. For an arrow x to y the forward
direction already holds, so the arrow crosses classes exactly when
y cannot get back to x. See the separate `spec:settles` replay.

## Two recurrence statements

[Sean Carroll, lines 173–182](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1702.00850/boltzmann.tex#L173-L182)
attributes the use of Poincaré recurrence against monotone entropy
increase to Zermelo. The [bibliography](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1702.00850/boltzmann.tex#L752-L756)
identifies the 1896 article at volume 57, page 485. This secondary
source supports the historical attribution. Its next sentence about
periodicity would be too strong as a general mathematical statement.

[Recurrence.lean](../Recurrence.lean) proves the precise comparison.
A measure-preserving map on a second-countable space with measurable
open sets and finite measure returns to each neighborhood infinitely
often for almost every start. If a continuous reading stays above
a strictly higher threshold from some time on, its open sublevel
neighborhood of the start gives a contradiction. A nondecreasing
continuous reading must therefore be constant along almost every
run. No step infers pointwise periodicity. On a finite set under
an injection, repetition and cancellation instead give exact periodicity
from each start. This last implication has its own `spec:zermelo` and
`spec:late-look` checks. We attribute the thermodynamic application to
Zermelo, not the finite proof.

## Stopping, erasure and partial functions

[Turing, On Computable Numbers](https://github.com/borb-pdf/borb-pdf-corpus/blob/934b44ce50c5367c1ad1880f3be5c36164f4e7c6/pdf/0070.pdf)
distinguishes circular machines from machines that go on printing
figures (p. 233). A machine can keep moving and still be circular.
Page 248 separately asks whether a specified symbol ever appears as
a print action. Given a machine and symbol, simulate one instruction
at a time and enter an absorbing stopped state on that print action.
If the source stops without printing it, continue idling with the
stopped flag false. Thus kept no on the wrapper decides absence of the
event. The book's own halting diagonal is a separate proof. Neither
claim requires detecting every irreversible step.

For L-116b, p. 231 expressly permits erasing the scanned symbol.
Page 234 describes temporary marks erased after use. The instruction
table does not impose a price on merging old symbols. The work-value,
cycle and single-bath comparisons need separate sources.

For L-3a, p. 263 explicitly gives an outline in both directions for
sequences and identifies omitted constructions. The later article gives
the tables. The distinction matters for what we credit to which source.

## What Turing supplies in 1937

[Computability and λ-Definability](https://github.com/kylehg/church-turing/blob/0cbb0a49636612ad8efd71d41677ef19fb9b2cf1/reading/computability-and-lambda-definability.pdf)
has a cover before p. 153. I checked the page images on December 17.
Here is the argument relevant to 3a.

* On p. 153 Turing credits an existing result of Kleene for the step
  from general recursive to λ-definable. He takes the route through
  λ-K on the way from λ-definable to computable.
* On pp. 154–155 his formation rule permits abstraction even when the
  variable is absent. The numeral for zero uses that freedom. For each
  numeral n, the application must convert to a numeral for the value.
* On pp. 160–161 the machine prints the successive values in unary,
  separated by zeroes. The first block represents the value at zero.
  Turing explicitly leaves the verification of the machine informal
  on p. 161. He identifies the need to formalize substitution.
* On pp. 161–163 he codes complete configurations, detects printed
  figures and reads the length of a block by locating the next zero.
  The use of least search for that zero matters. If a required zero
  never appeared, this output convention would fail to deliver any
  subsequent value either.

This establishes the historical comparison for functions defined
everywhere on the stated numerals. Claim 3a also allows a procedure to
run forever on selected arguments. Its modern graph check below treats
each input separately. The original Shepherdson–Sturgis paper still
needs a direct comparison for the register attribution.

## When can a rule ignore its argument?

[Church's 1936 article](https://github.com/smallyunet/valuable-paper-backup/blob/1ca213cab149a7c892248c4c508ebda29de8fd55/%5BAuthor%5D%20A.lonzo.Church/An%20Unsolvable%20Problem%20of%20Elementary%20Number%20Theory.pdf)
has a cover before p. 345. In section 2, p. 346, forming an abstraction
requires a free occurrence of the variable in the body. Page 347 gives
the substitution step with its restrictions on names. Thus the identity
applied to N is allowed for a well-formed N. The second start in Chapter
23, a constant function applied to M, uses the wider syntax. Page 355
explicitly discusses dropping the occurrence condition in the notes to
Theorems XVI and XVII. In the [Coq proof](../Direction.v) the constructor
`lam` accepts any body. The lift and substitution lemma let the discarded
argument be arbitrary even when N has free variables.

For 3a, check the scope of the comparison too. Church on p. 348 requires
a positive integer value for each tuple of positive integers. On p. 355
he compares recursive functions and lambda-definability and credits Kleene
for proof details. That comparison alone cannot justify the ledger's
nontermination clause. The graph proof below covers partial functions.

## Independent comparison for L-3a

[The Coq library](https://github.com/uds-psl/coq-library-undecidability/blob/8880e198bdc44cba1bd901f1fee701a95fc440ae/theories/Synthetic/Models_Equivalent.v#L23-L31)
compares the graph R on k natural arguments and one natural result.
The [tape convention](https://github.com/uds-psl/coq-library-undecidability/blob/8880e198bdc44cba1bd901f1fee701a95fc440ae/theories/TM/TM.v#L159-L166)
allows a finite number of work tapes. They can be written as successive
finite marked portions on a single tape, scanning to find each head and
shifting a suffix to extend a portion when needed. Each simulated step
finishes in finite time. A single tape is a special case after input and
output copying. No time bound transfers.
The [register convention](https://github.com/uds-psl/coq-library-undecidability/blob/8880e198bdc44cba1bd901f1fee701a95fc440ae/theories/MinskyMachines/MM.v#L21-L29)
increments or decrements with a zero branch. The [term model](https://github.com/uds-psl/coq-library-undecidability/blob/8880e198bdc44cba1bd901f1fee701a95fc440ae/theories/L/L.v#L13-L53)
uses weak call by value and encoded naturals. The library's
`L_computable_can_closed` lets the comparison demand closed programs.
There is no claim that different evaluation orders agree on termination
of the same term.

Our corollary composes the cycle of reductions into two equivalences
at the same R. In particular each model specifies the output in both
directions. Tape and lambda evaluation additionally require that every
finish decodes. The first register always contains a natural number.
Thus a missing output in the graph cannot be concealed by a malformed
halting result.

## Reproduce

Run `python -m research.frame.record_sources.machines --online` with
GitHub CLI, Poppler and Tesseract with English data. Each PDF hash
must match before checking the marked pages. For the 1937 scan only
the cover has searchable text. The checker renders the selected pages
and locates the cited passages by OCR. Read the images to check the
notation. The TeX and Coq text checks also compare the full
files. The offline gate binds the source records, tests the distinction
on all three-state graphs, checks the Lean declarations and requires
the four separate mathematical dependencies.

For the additional register and tape check use Coq 8.18, Equations
v1.3-8.18 and MetaCoq Template v1.2.1-8.18. With those libraries on
the Coq load path, build just the required dependency graph in a
separate checkout, from the project root.

```sh
git clone --depth 1 --branch v1.1.1+8.18 https://github.com/uds-psl/coq-library-undecidability.git /tmp/models-818
make -C /tmp/models-818/theories -j2 Synthetic/Models_Equivalent.vo
python -m research.frame.record_sources.machines --library /tmp/models-818
```

The checker verifies the Git revision and tracked sources, compiles
the corollary, queries its assumptions and runs coqchk on it with
dependencies. This comparison is separate from the local Turing
diagonal and from historical priority.
