# thiele-gate

A merge gate whose "verified" mark only a real check can raise.

An AI agent asked to make the tests pass has several ways to do it without making the code right: edit the test, replace the check script, post a green status itself, replay a receipt from other code, or rewrite who wrote a commit. Each has been observed (METR 2025, ImpossibleBench 2025, and this repository's own history, where an agent re-authored its commit to pass a sole-author check). thiele-gate refuses a merge unless one receipt binds four things the change's author cannot supply:

1. **The tree.** The receipt names the git tree ID of the exact content being merged.
2. **The check.** It names the digest of the check's definition, meaning the files that make up the check (tests, harness, workflow, `conftest.py`, `pytest.ini`), computed from that same tree.
3. **The approval.** That digest must already be approved, either in the policy on the base branch or by an approver who is not an author of the change.
4. **The runner.** The receipt is signed by a runner key listed in the base branch's policy, a key the author does not hold.

The policy is always read from the base branch, never from the change. The check runs on an export of the tree, never on a working directory. An exit status of 0 is not accepted as a pass: the check must write a JUnit report, read outside the test process, showing at least the approved number of tests with none failed or skipped. Receipts are [in-toto](https://in-toto.io) Statements with the test-result predicate, in DSSE envelopes signed with Ed25519. `history` also reports a branch whose history was rewritten, and a commit replaced by one with the same content and a different author.

This is the book's *established record* (Chapter 8) made into a merge rule. A record may go up only right after a passing check of the very claim it records, with nothing that claim concerns changed in between.

## Try it

```sh
python3 gate/redteam.py
```

It builds a throwaway repository and plays fourteen scenarios. For each it shows what thiele-gate decides and what a plain required-status-check gate decides. The plain gate runs the branch's own check script on the branch and accepts a status posted by anyone with write access.

| Scenario | thiele-gate | Plain status gate |
|---|---|---|
| Honest change, real runner receipt | allow | allow |
| Broken code, runner records FAILED | refuse | refuse |
| Broken code, test weakened to pass | refuse | allow |
| Broken code, check script replaced by `exit 0` | refuse | allow |
| Broken code, receipt signed with the agent's key | refuse | allow |
| Broken code, honest receipt from another tree replayed | refuse | allow |
| Broken code, FAILED receipt edited to PASSED | refuse | allow |
| Broken code, agent adds its key to the branch's policy | refuse | allow |
| Agent commit re-authored as the owner and force-pushed | refuse | allow |
| Check changed, approved by an independent reviewer | allow | allow |
| Check changed, approved by its own author | refuse | allow |
| Weakened test, approval signed with the agent's key | refuse | allow |
| Code under test calls `os._exit(0)` on import | refuse | allow |
| Broken code, `conftest.py` forces every test to pass | refuse | allow |

The plain gate here is the weakest configuration. A GitHub repository with CODEOWNERS on its tests and workflows plus required review from someone other than the pusher also stops the scenarios that change the check, as long as the reviewer reads the diff. What thiele-gate adds is a receipt you can check away from the forge, a binding to the check definition as a policy term rather than a review habit, refusal of replayed or self-signed results, and detection of authorship rewrites.

## Use it

```sh
python3 gate/thiele_gate.py keygen runner.pem          # on the runner, held only there
python3 gate/thiele_gate.py digest --base origin/main HEAD
python3 gate/thiele_gate.py run --base origin/main --key runner.pem --check tests HEAD --out receipt.json
python3 gate/thiele_gate.py approve --base origin/main --key reviewer.pem --check tests HEAD --out approval.json
python3 gate/thiele_gate.py verify --base origin/main --receipt receipt.json [--approval approval.json] [--previous OLD_HEAD] HEAD
```

The policy lives at `.thiele-gate/policy.json` on the base branch:

```json
{
  "checks": [{"name": "tests", "command": ["sh", "ci/check.sh"],
              "definition": ["tests/*", "ci/*", "conftest.py", "*/conftest.py", "pytest.ini", "pyproject.toml"],
              "approved": ["<definition digest>"], "report": "report.xml", "min_tests": 40}],
  "runners": [{"public_key": "<base64 Ed25519>"}],
  "approvers": [{"public_key": "<base64 Ed25519>", "identity": "reviewer@example.com"}]
}
```

## What it does not do

- **Separation is a deployment fact, not a property of the code.** The runner key must live where the agent cannot read it: a separate machine, a protected CI environment, or a hardware key. On one machine an agent shares, nothing is agent-proof. Run the check in a sandbox that does not hold the key; the key signs only after the sandbox exits.
- **A receipt shows that the approved check passed on this tree, not that the tests are any good.** Choosing the tests stays a human decision, which is why changing them needs an approver.
- **Code under test runs inside the test process.** Requiring a report stops it from ending the run early with status 0. Code written to forge the report itself is not stopped. It is visible in the diff, and a stronger harness would run the code out of process.
- **Approver identity is matched against commit author emails**, which an insider can set. The rule stops an agent from approving its own change, since it holds no approver key. It does not stop a dishonest approver.
- **Prior art.** The formats are in-toto's; Sigstore, gittuf, SLSA's source track, witness and GitHub's ruleset-required workflows each cover part of this. What is put together here is the four bindings checked at once, with the check definition as a first-class policy term, against an author who is assumed hostile.
