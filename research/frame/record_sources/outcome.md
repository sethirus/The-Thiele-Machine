# Can two complete histories meet?

Claim 85 reports a debate. The examples have different mathematical
answers under different descriptions of the state. It is not a claim
about which description nature obeys.

* **Dome.** Gisin, [lines 84 and 233](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1803.06824/randomNumbers_10.tex#L84),
  treats Norton's dome as an exception to the deterministic initial
  value picture. The actual trajectories and the size of the exceptional
  set depend on the force law. This review requires the independent
  [motion and area proof](../../../monograph/checks/lean/ThieleBook/DomeMotion.lean)
  of 84b. Existence of the meeting paths does not imply positive area.
* **Measurement.** Stoica, [lines 114–128](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1601.02598/time-symmetric-collapse.tex#L114),
  contrasts the usual update after detection with uninterrupted
  unitary evolution. A unitary preserves inner products and has its
  adjoint as inverse. A particular pointer reading need not determine
  the joint state. For an actual stochastic rule see Allori, Goldstein,
  Tumulka and Zanghì, [lines 175–207](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/quant-ph-0603027/bmgrw.tex#L175).
  The square root of the positive Gaussian multiplies the incoming
  wave function before normalization. For a specified centre and
  particle the output determines the incoming ray. The inverse can be
  ill-conditioned. Hiding a label can be decisive even in two dimensions.
  [Outcome.hidden](../Outcome.lean) needs the two swapped inputs in
  the allowed class for the converse. It does not assume that an
  arbitrary restricted class contains them. This concerns possible
  histories, independently of statistical inference from repeated
  observations. It does not decide any experimental bound in 108a or 108b.
* **Evaporation.** In his [2005 account](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/hep-th-0507171/hep-th-0507171.tex#L131)
  Hawking describes the earlier thermal approximation (147), links it
  to his 1976 paper (260), recalls taking the loss side of the bet
  (231) and argues for preservation in a scattering calculation (131).
  He qualifies its formulation by the asymptotically AdS boundary
  conditions. A remote observer losing sight of the coin does not
  determine whether the full dynamics preserves information.

Run `python research/frame/record_sources/outcome.py --online`
to fetch the four pinned TeX copies, check the passages and full hashes,
compute both probabilities exactly, elaborate the general proof and
inspect its assumptions. The [snapshot](outcome.json) identifies the
GitHub mirror used here. The original pagination of Norton (2008),
the text of Hawking (1976) independent of his retrospective, and
correspondence of these copies to publisher editions remain for SOURCES.
