# Assurance and scope

A result is true when the argument for it is correct, and the arguments are written out in the monograph, on the page. The formal and executable checks described here are tools for catching mistakes in those arguments and in their formal versions; none of them is the reason to believe a result. This repository separates formal proofs from executable tests. A result is described by the strongest category it actually satisfies; a generated file or a passing test is not treated as a proof merely because it is committed.

## Checked Coq results

The active Coq project (`coq/_CoqProject`) is the source of truth for the formal corpus. The checked surface includes:

- the abstract model: priced record systems and the toll over any order (`coq/kernel/foundation/AxCore.v`), the certification system with the universal floor for any substrate (`coq/kernel/nfi/UniversalCertificationCost.v`), the member predicate, the flat reading as a non-member, the latch as the smallest member and the history lift (`coq/kernel/foundation/AxThiele.v`), the least price for the lift (`coq/audit/AxThieleLeast.v`), with the permanent-certificate, pricing, entropy and narrowing results beside the floor in `coq/kernel/nfi/`;
- the record axis and its extensions over any base (`coq/kernel/foundation/`), the record over any order (`coq/kernel/foundation/Ax*.v`), and the results showing that each premise is needed (`coq/kernel/foundation/Nec*.v`);
- the small models of `minimal/`: the smallest machine (`minimal/Napkin.v`), the step law, merges and fresh states, the sliced definition and its window, and the verifier corollary stated abstractly;
- the structural undecidability interface, its natural-number instance, and the recursion theorem and Rice's theorem (Henry Rice, 1953: no program decides a property of what programs do unless it holds of every program or of none) for the lambda calculus L (`coq/kernel/nfi/StructuralUndecidability.v`, `coq/kernel/foundation/LRecursion.v`);
- the stated finite models of external systems in `coq/kernel/reductions/`, the calorimeter protocol in `coq/kernel/thermodynamic/`, and the pointer-criterion models in `coq/kernel/frontier/`;
- the assumptions and dependency closure reported by the proof gates.

These theorems establish only the propositions stated by their types. A model of an external system covers the model only; the deployed system is outside it.

## Proof files beside the book

Run `python -m scripts.proof_links --list` to trace each Coq and Lean source
under `monograph/checks` and `research` to review IDs. A dependency is a
file whose digest a review checks. A supplement gives a related example
or supports work still under review. Only the individual statements in
the proof and its hypotheses determine what it establishes. Neither
type of link certifies every sentence in a file.

Use `python -m scripts.proof_links --replay` for six supplementary Coq
files. The three opening examples deal with finite probability weights,
whole-number entropy inequalities and a particular two-bit rotation.
A correlated start can make both parts individually more predictable.
The example permits reopening. It therefore respects the restriction
in Claim 91 on a unitary that preserves the entire shut subspace.
The other three files prove the landing-pile characterization in 51b,
the motions on the dome in 83 and a conditional exclusion used for T26.
The exclusion still needs the numbered table to pass its check.

The research supplements have separate replays for the
[one-bath cycle](../research/frame/one_bath.md),
[whole reserve](../research/frame/growth/two_wheel.md),
[visit reduction](../research/frame/visit_reduction.md),
[price comparisons](../research/uncomputation/tree_marks/marginal.md)
and [board addresses and prices](../research/uncomputation/tree_clock_tools/README.md).
The Lean book entry point collects imports for BUILD.
COVERAGE also requires a claim-by-claim reading of the surrounding
prose, data, assumptions, and code. `python -m scripts.coverage` splits
every chapter and appendix of the book and every research note into
sentences and table rows and requires one record per sentence in
`docs/coverage`: register IDs, the Sources review, a checked arithmetic
expression, or `story` for narrative and process lines. An edited
sentence has a new key, so the check fails until it is read again.
`research/frame/check_coverage.py` replays the reading, the figures no
other review carries (`research/frame/coverage_figures.py`), the file
links above, and a scan of every active Coq and Lean file for axioms,
`Admitted`, `admit`, `sorry` and undischarged parameters.

## Executable verification

The repository runs source-level probes, dependency-enabled `coqchk` over every module of the project, the assumption receipt, the Inquisitor proof audit, the kernel-conversion vacuity audit, and the Python test suite. These establish reproducibility and the behavior of the tested finite cases. They do not extrapolate finite traces to all states or all executions.

`minimal/nofi_demo.py` rebuilds the quantitative floor with Python's standard library alone; it is a finite sweep, and it proves nothing beyond the cases it runs. `scripts/break_it.py` searches every small machine for counterexamples to the counting results about keeping and runs a control with each premise dropped; it is a search, not warrant. Each chapter of the monograph that counts something has its own check in `monograph/checks/`, which tries every small case of that chapter's claims and prints its failures; `tests/test_book_checks.py` runs them all and compiles the short formal proofs beside them. `scripts/bead_erasure_sim.py` (needs numpy) is a simulation of a model with the numbers of Bérut and colleagues (2012), not a measurement.

## Historical hardware disclosure

Earlier releases of this repository carried a 51-instruction virtual machine, a Kami CPU, generated RTL and an FPGA bitstream. That material is preserved at tag `v3.3.0` and in its Zenodo version, and its later development, through commit 7157ce1b, is preserved at the tag `archive/big-build-2026-10-05`; [`TECHNICAL_DISCLOSURE.md`](../TECHNICAL_DISCLOSURE.md) describes it as a historical disclosure. None of its assurance claims applies to the current tree, which contains no hardware and no virtual machine.

## Vocabulary used by the documents

- **Proved**: argued in full (in the monograph, for the results it states), with a formal counterpart in the Coq source and its required dependencies.
- **Tested**: exercised by an executable gate or finite regression suite.
- **Cited**: a result from the literature, named with its source and not re-proved here.
- **Assumed**: supplied as a premise of a theorem or gate.
- **Outside scope**: deliberately not claimed by the model or gate.

Real limitations stay visible in the relevant theorem and document. Apart from the dated timeline in TECHNICAL_DISCLOSURE.md and the monograph's own history, the documentation does not describe the order in which a result was discovered, repaired, or deferred.

<a id="completion"></a>

## Completion

[The register](../PROJECT_INDEX.md#tier-1) is append-only. Each proof-map ID also gets an independent scope review, including rows carrying evidence from a prior edition. An open review says what still needs checking. It does not revoke a theorem.

- `make closure-status` checks inventory integrity and lists work. Use `make closure-list` to print all obligations and their full wording as Markdown. Registered checks still need a fresh replay. Invalid or missing entries are errors.
- `make closure` refuses sign-off if even one review is missing. Once every review is registered, it requires every replay to pass. Run `python3 scripts/check_closure.py --mode replay` to exercise the registered checks while work remains open. Every registration in [the checker](../scripts/check_closure.py) binds a specific question to its evidence by content digest and an executable verifier. A change to the question or evidence requires renewed review. Add a verifier only after inspecting the statement and proof. Include its dependencies in the review. Extend the pinned inventory when adding work. Keep previous IDs and requirements intact.
- The proof replay needs Coq, Python with the pinned pytest, and Lake with the [book's Lean toolchain and pinned libraries](../monograph/checks/lean/README.md). In CI the book job runs the main replay. The reservoir job rebuilds the shared Lean proof once for nine related reviews. Both jobs must pass on the same revision. Strict closure still requires the full unpartitioned replay. Separate required jobs check the five-register clock and the four height-six tree searches with 9, 10, 11 and 12 places. Further jobs check the thresholds, the marked clocks and the two routes to a common board at height six. Each search has a fresh runner. The full release check still covers every partition. The Python suite and the full proof jobs still run separately. For rows 92b–c Coq reports the standard real-number decision principles and dependent functional extensionality. The replay checks the specific list for each theorem. Lean separately checks the supremum argument and the channel calculation with its own assumption guards. The one-site hypothesis remains explicit.
- For mathematics, bind the manuscript and exact statement passages, proof map and formal source. Check that the formal theorem actually asserts the printed result and that all hypotheses are discharged or stated. Replay the compiler, audit assumptions and check any external certificates with a verified checker. Test that a weakened statement or damaged witness is rejected. For empirical work bind the registered protocol, observations, scorer and report. For editorial work bind the inspected edition, decisions and outputs. Review includes substance, scope and attribution. A digest checks identity only.
- Run **CI (Full)** on the exact candidate with **Require project closure** enabled. Require every job, the explicit closure step and the full vacuity sweep to succeed. Review the commit, all reports and every changed page before declaring completion. CI uses `--require-passes` to reject skipped tests, expected failures, collection without execution and unapproved deselection. The five-register kernel replay runs in a separate required job. Ordinary builds can succeed while research is open. A local pass alone cannot certify the final revision.

A person able to change the checker can also change its rules. Review changes to the inventory, tests, workflows and verification code with the same care as changes to the proofs. Neither a program nor a signature can decide whether the prose faithfully matches the formal statement.
