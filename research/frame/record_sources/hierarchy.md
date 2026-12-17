# A fixed number of certificates

Claim 63c makes two conditional statements. The first existential level
is NP, and P already sits inside NP by ignoring the certificate. A
strict difference therefore shows up at level one. In the other case
every fixed level reduces to P. Which case occurs is the open question.
The register reviews the implications and the references. It does not
count either answer as proved.

## Check the sources

* [Stephen Cook, The P versus NP Problem](https://github.com/lean-dojo/LeanMillenniumPrizeProblems/blob/603053dc267cf3efe422f438eb78098c0ececd6f/Problems/PVersusNP/references/clay/pvsnp.pdf)
  gives the deterministic clock on p. 1, the checking relation and
  ignored witness on p. 2, and uses the conditional collapse on pp. 8–9.
  The [download manifest](https://github.com/lean-dojo/LeanMillenniumPrizeProblems/blob/603053dc267cf3efe422f438eb78098c0ececd6f/scripts/clay_refs.py#L54-L58)
  identifies the Clay URL and digest. Cook's checking relation encodes
  a pair with a separator. Encoding a finite alphabet by fixed-size bit
  strings changes length by at most a constant factor. Handle finitely
  many very short inputs directly if a pure power bound needs it.
* [Lance Fortnow, lines 91–96](https://github.com/fortnow/AI-Papers/blob/d7a0e31ea7847a36bd255226119a2f0e0015c2b3/ph-like-ah-oracle.tex#L91-L96)
  attributes the oracle hierarchy to Meyer and Stockmeyer and the
  alternating bounded description to Wrathall and Stockmeyer. This is
  the historical source used here. The book argues with the latter
  description. No oracle characterization is needed in the proof.
* The [ATLAS definitions](https://github.com/facebookresearch/atlas-lean/blob/37170f320020609a80ef343ebe3b2bbc143e4305/CSLibExt/Computability/Complexity/Classes.lean#L430-L472)
  alternate existential and universal strings, with length at most a
  polynomial of the original input, and take a union over natural k.
  The [machine proof](https://github.com/facebookresearch/atlas-lean/blob/37170f320020609a80ef343ebe3b2bbc143e4305/CSLibExt/Complexity/KeyTheorems/PHCollapse.lean#L413-L537)
  explicitly checks the local bound, uses complement for universal
  blocks and extracts a fixed k from union membership. This comparison
  is a source reading. The following Lean replay is independent.

## What Lean checks

[Hierarchy.lean](../Hierarchy.lean) quantifies over the permitted base
tests. It includes a choice of acceptance bit and permission to skip a
fixed number of leading argument fields. These cost a scan and a final
bit test for polynomial-time programs. A context carries the original
bit string and a stack of earlier choices. The size expression counts
a delimiter per stacked string, so even an empty string costs space.
For example, double each data bit and use 01 as a separator. The
encoded length is between this size and twice this size. A malformed
encoding can be rejected on a scan.

The bound language uses constants, original length, total size, addition
and multiplication. At each fixed stage it is polynomial in the current
packed length. Any bound in original length remains valid after
stacking, because the verifier still has that original string. For a
usual NP checker on a packed tuple, use a polynomial upper bound in
total size and reject any witness exceeding the precise cap. Conversely
the total-size bounds allow ordinary polynomial length verifiers. Pair
encoding and projection are polynomial, so this represents the ordinary
P and NP classes on encoded tuples. The usual hierarchy with one
original-length bound is included in the version proved here. Its first
level already covers NP by taking the stack initially empty.

The induction proves the implication for every fixed k, with no promise
of a uniform bound when k is itself an input. The reverse implication
uses level one. The Lean file proves this logical argument for arbitrary
base tests. The encoding comparison above explains its application to
polynomial-time machines. No part proves an oracle equivalence, a
uniform polynomial for unbounded alternation or a resolution of P vs NP.

Run `python research/frame/record_sources/hierarchy.py --online` to check
the [source receipts](hierarchy.json), four pages of Cook and the seven
Lean declarations. Without the flag the same proof runs offline with
the recorded sources. The gate rejects changed assumptions.
