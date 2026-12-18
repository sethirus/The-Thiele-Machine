# Finishing The Thiele Machine

Use [the completion register](../PROJECT_INDEX.md#tier-1) for this work. Follow Devon's [reading guide](../docs/editorial/reading-guide.md). Treat this as a standing instruction for each authorized continuation. Respect later instructions to pause, inspect only, or change direction.

1. Fetch the current work/thesis revision before resuming. Preserve local work. Run `make closure-status`, inspect the latest [work log](../PROJECT_INDEX.md#work-log) entry and read the actual claim, proof and verifier. Take the first open dependency you can advance. Add newly found gaps to the register immediately, including claims outside the printed ledger.
2. Work the proof from its definitions. Try to break it at the boundaries. Write it for a first-time reader in both editions, check the mathematics in Coq or Lean and connect the exact statement, proof map, tests and review. Check all affected papers, public descriptions, examples and printed pages. Keep failed attempts that expose a real boundary.
3. Continue after each result. A stuck approach calls for another proof, reduction or counterexample attempt. Record the exact obstruction, evidence and next experiment and work other open items. A timeout, missing data, external conjecture, project deadline or context reset never closes an item. Leave a reproducible handoff on interruption.
4. Retain every ID and its original burden of proof. Add subclaims when needed. Never weaken a statement to fit a check, silently drop a hypothesis, count an assumed conclusion, rename a result to escape review, disable a gate or substitute samples for a general proof. Distinguish original proofs, citations, definitions, experimental results and beliefs. Report failed predictions.
5. An item needs a substantive, claim-specific replay and review. Read the evidence before accepting it. Never use a success flag, file existence, a theorem name, a test count or a previous edition's result as sign-off. Use [the verification procedure](../docs/ASSURANCE.md#completion). Ordinary CI reports progress. Reserve final completion for zero open obligations, successful strict verification and review of the exact final revision. Disclose every exception as open.
6. Require both the [cross-model synthesis and the breakthrough](../research/frame/synthesis.md) in addition to all previous work. Prove the shared result, use it in the advance, and check the comparison independently. Keep SYNTHESIS, BREAKTHROUGH and ADVANCE open until their separate requirements hold. No amount of unrelated progress satisfies them.
7. Preserve Devon's authorship. Keep working records outside the published text. Publication, merging and sharing require their own authorization.

## Continuation and stopping rule

Keep working until every step available locally or online has been carried
out and checked. After each result, commit or failed attempt, refresh
`make closure-status` and start the next available step without waiting
for another prompt. Use [the handoff](../docs/review-handoff.md) for context.
The live register takes precedence over counts in earlier reports.

Batch verified local changes before pushing to work/thesis. Check the
active run and its revision before each sync. A full tree replay can take
hours. Let the active run finish while working on independent reviews.
GitHub can replace an older pending run with the newest pending revision.
A cancelled run supplies no sign-off, and checks on an earlier revision
cannot certify the head. Report changes in the open count separately
from partial proofs, test totals and commits.

Before reporting that all available work is exhausted, inspect **every
remaining ID**, including release work. Complete independent parts of a
blocked review. Try another proof or falsification, another accessible
primary source or another way to reproduce the result. While a check runs,
advance independent work and return to inspect the outcome.

For each remaining ID record the revision, the attempted check and its
result, the alternatives tried, the exact external input or action still
needed and the next check when it becomes available. Recheck these
dependencies on resumption. Difficulty, an interrupted run or a stale
handoff cannot establish that further work is impossible. If interrupted,
save the last verified result and the next runnable step. Respect an
explicit request to pause.

An externally blocked register stays open. Only the owner withdraws a named task, in [the withdrawal table](../PROJECT_INDEX.md#withdrawn) with a date, a commit and a reason; the row keeps its wording, and a withdrawal is never a way round a proof. Final sign-off still requires
zero open reviews, `make closure` and successful strict CI on the exact
revision under review. Keep the original proof and evidence requirements
in force throughout.

## Commit checks and CI access

Run `make install-hooks` once in each checkout. The installer also supports
linked Git worktrees and repairs a missing executable bit on an already
configured hook.

The hook runs local builds and tests; it does not call GitHub or need a token.
It requires the Coq toolchain used by CI (Coq 8.18 and CSDP; see
[native reproduction](../docs/REPRODUCTION.md)), the Python dependencies in `requirements.txt`. Building the book separately
requires LaTeX. Stage the changes you intend to commit
before committing. Since generators and tests read the working tree, the hook
rejects unstaged tracked changes and non-ignored untracked files. Stash unrelated
work with `git stash push --keep-index --include-untracked` if needed, and restore
it after committing. Ignored compiler caches can remain in place.

The hook builds the proofs, regenerates the dependency graph, re-probes staged
vacuity targets and runs a fast test subset with `CI=true --strict-backends`. It
takes minutes, not an hour. The assumption receipt, the full pytest suite and the
Inquisitor run in CI; set `THIELE_HOOK_FULL=1` to run them in the hook as well
(the regeneration workflow does). Generator errors, bad vacuity verdicts
(including probe errors), missing tools and test failures block the commit.
Diagnostics remain visible. After the tests, it checks working-tree/index
agreement again. If a gate fails, review its output and `git diff --cached`
before retrying; outputs from earlier successful generators may already be staged.

## Starting CI (Full)

`CI` runs automatically on branch pushes and pull requests. `CI (Full)` currently
runs on a schedule or manual dispatch. A passing local hook does not replace its
full vacuity sweep. Before merging,
verify both workflows succeeded on the current PR head commit. Regular runs
check progress. For final review dispatch CI (Full) with
`-f require_closure=true` and check its strict replay revision against the
commit being reviewed.

```sh
gh workflow run ci-full.yml --ref <branch-name>
gh run list --branch <branch-name> --workflow ci-full.yml
```

A dispatch error `403: Resource not accessible by integration` means the calling
token cannot perform this operation. Starting a workflow requires repository
**Actions: write** permission; changing `permissions:` inside a workflow only
affects that workflow's job token and cannot grant access to a Codespace.
See [GitHub's dispatch permission documentation](https://docs.github.com/en/rest/actions/workflows#create-a-workflow-dispatch-event).

Build and reproduce with native tools and repository-managed dependencies.
Docker and devcontainer configuration are not supported. Run
`python3 scripts/reproduce_coq.py` for a fresh source-only proof rebuild; see
[native reproduction](../docs/REPRODUCTION.md).
Repository configuration does not grant GitHub account permissions.

For an existing Codespace, authenticate GitHub CLI with your account:

```sh
env -u GITHUB_TOKEN -u GH_TOKEN gh auth login --hostname github.com --git-protocol https --web
env -u GITHUB_TOKEN -u GH_TOKEN gh workflow run ci-full.yml --ref <branch-name>
```

Unsetting these variables for the command makes the CLI use its stored login
instead of the limited Codespaces token. GitHub requires browser authorization;
the repository cannot grant itself these account permissions.

Alternatively, provision a fine-grained token as a Codespaces user secret named
`GH_TOKEN`, restricted to this repository with **Actions: read and write**. GitHub
CLI gives `GH_TOKEN` precedence over `GITHUB_TOKEN`. Enter tokens only in GitHub's
secret settings or a secure local prompt; do not commit them.
