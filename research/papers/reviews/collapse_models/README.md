# Which collapse equations keep the even mixture, and what did the radiation search exclude?

This is a review of three entries in the completion register: ledger rows
108a and 108b, and the remark "What follows from it"
(`spec:thesis-consequences`) in the math specification. All three rest on
the same papers. The papers were read on December 17, 2026. The review
records what each paper says, where, and in which version. It gives each
printed sentence a verdict, writes out the calculations, and lists exact
replacement text where a sentence says more than its source.

**Status on December 20, 2026.** The text proposed below is now in the book and the ledger, and `verify.py` exits with status 0 on the current text. The verdicts and the quoted "now" text record the book as read at the review's base commit.

[The passage record](passages.json) holds the links, versions, digests and
short identifying fragments. [The checker](verify.py) compares that record
with the current text of the rows and the remark and runs the finite
calculations.

## What was read

| Source | Version read | TeX file read |
|---|---|---|
| Carlesso, Donadi, Ferialdi, Paternostro, Ulbricht and Bassi, "Present status and future challenges of non-interferometric tests of collapse models" | [arXiv:2203.04231v1](https://arxiv.org/abs/2203.04231v1), 8 March 2022, the only arXiv version | `preprint-arxiv.tex` |
| XENON collaboration (E. Aprile and 177 coauthors), "Challenging Spontaneous Quantum Collapse with XENONnT" | [arXiv:2506.05507v2](https://arxiv.org/abs/2506.05507v2), 24 March 2026 | `main.tex`, `supplemental.tex`, `authors.tex` |
| The same, earlier version | [arXiv:2506.05507v1](https://arxiv.org/abs/2506.05507v1), 5 June 2025 | `main.tex` |
| Smirne and Bassi, "Dissipative Continuous Spontaneous Localization (CSL) model" | [arXiv:1408.6446v2](https://arxiv.org/abs/1408.6446v2), 6 August 2015 | `csl-d-bis.tex` |
| Allori, Goldstein, Tumulka and Zanghì, "On the Common Structure of Bohmian Mechanics and the Ghirardi–Rimini–Weber Theory" | [arXiv:quant-ph/0603027v4](https://arxiv.org/abs/quant-ph/0603027v4), 4 June 2007 | `bmgrw.tex` |

SHA-256 of the TeX files, in the order of the table:

```
5b9498fbb6cf84373ef2c955e8367259f2deb830e529d4ea3da88ebf744a9b4d  preprint-arxiv.tex
4f66b70bc4cc2376176c0c8a40357b89d95c300cecdb36afd2fb7526315b1cad  main.tex (version 2)
440fc64d9ad0fc0c6d37547afdaaa706a78083ecadc82960733da176bf0e1126  supplemental.tex (version 2)
11d2bee253086b81076ebbde0f84de0d18b03dbedf4d231c71a9985b8000c05b  authors.tex (version 2)
872dabed5cd0c23a2c61c158e8aa66b31b538d52c74de1edd8b376a00b2cd1dd  main.tex (version 1)
4a882d6544c8c1c89f834e20470ab8f87daa39db3dcd29d1448e54895c213a07  csl-d-bis.tex
e23288d3278c4f656dd231afd61579d1b824716133a56d2ed4308627b54f8c9c  bmgrw.tex
```

The digests of the source archives and PDFs are in the passage record.
Page numbers below refer to the arXiv PDF of the version named. Line
numbers refer to the TeX file.

Three things could not be read.

* The Nature Physics text of Carlesso and coauthors. The article page
  showed the abstract and the bibliographic data (volume 18, issue 3,
  pages 243–250, published 17 February 2022, DOI
  10.1038/s41567-021-01489-5). The body is behind a subscription. Every
  statement below is from arXiv version 1.
* The Physical Review Letters text of the XENON paper. The publisher
  answered both requests with a browser check (HTTP 403). The words the
  book quotes agree with arXiv version 2 and differ from version 1, so
  version 2 is the one reviewed. The journal title printed in the book's
  Sources was left unchecked here.
* The Scientific Reports text of Smirne and Bassi. Its journal reference
  is taken from reference 90 of Carlesso and coauthors. The arXiv record
  calls version 2 "closer to published version".

Smirne and Bassi's paper is absent from the book's Sources. It is here
because Carlesso and coauthors describe the cooling models in one
paragraph of prose and print no equation for them. They cite this paper
for the equation.

## The sentences

A verdict is one of *supported*, *supported with qualification* and *not
supported*. Each qualification is given in full in the passage record.

### Row 108a

| | Sentence | Verdict | Where |
|---|---|---|---|
| a1 | In the commonly tested collapse models, the average update keeps an even spread even | Supported with qualification. True of the white-noise CSL and DP equation and of the averaged GRW jump. The reading is the author's, as the row says | Carlesso Eq. (2), p. 2. D1, D2, D3 below |
| a2 | Experiments look for heat or radiation from the added noise | Supported | Carlesso §2.1 with Eq. (3), p. 4, and §2.4 with Eq. (6), pp. 5–6. XENON abstract |
| a3 | That signal alone would say nothing about a fee on an individual outcome | Supported with qualification. Neither paper says it. It is an inference, and the row does not mark it as one | Carlesso p. 2 after Eq. (2). Smirne and Bassi Eqs. (18)–(20), p. 5. D7 |
| a4 | The XENON team reports that its radiation search rules out the originally proposed settings of the continuous spontaneous localization model | Supported with qualification. The team's sentence is narrower. A replacement is proposed | XENON v2 abstract, pp. 2, 4 and 5. D6 |
| a5 | (attribution) cited …; that their averaged equations keep the even spread is my reading of Carlesso and five coauthors' equation | Supported with qualification. It has to cover a3 as well. A replacement is proposed | |

### Row 108b

| | Sentence | Verdict | Where |
|---|---|---|---|
| b1 | Some collapse models let the system cool toward a temperature of their own | Supported with qualification. The paper says the system thermalizes. A colder system is warmed | Carlesso §3, p. 7. Smirne and Bassi Eq. (32) and p. 6 |
| b2 | Their average update can move an even spread toward thermal equilibrium | Supported with qualification. The equation is in Smirne and Bassi, which the row and the Sources do not name | Smirne and Bassi Eqs. (25), (26), (32) and the appendix. D4, D5 |
| b3 | The radiation search still allows a wider range of settings for such models | Supported with qualification. The search set no limit for these models. It says the range remains to be probed | XENON v2 p. 5, last paragraph of the summary |
| b4 | (attribution) cited …; the reading is mine | Supported with qualification. A replacement naming the equation is proposed | |
| b5 | (Sources) no entry for Smirne and Bassi | An entry is proposed | |

### The chapters the two rows cite

| | Sentence | Verdict | Where |
|---|---|---|---|
| a7 | Chapter 21: The commonly tested versions add noise but leave the identity operator unchanged. | Supported with qualification, as a1 | |
| a8 | Chapter 21: It found no signal attributable to collapse. | Supported. Local significance 0.3σ for CSL and 0.2σ for DP | XENON v2 p. 4 |
| a6 | Chapter 21: The team reports that the settings originally proposed for this model "are experimentally excluded for the first time." | Supported with qualification. The quoted words have another subject in the paper. A replacement is proposed | XENON v2 abstract |
| b6 | Chapter 21: In those versions, Matteo Carlesso and five coauthors write, "the system eventually thermalizes to a temperature T₀, which is a further collapse parameter." | Supported. The quotation is exact | Carlesso §3, p. 7, TeX line 340 |
| b7 | Chapter 21: The XENON collaboration reports that a wider range of settings in these versions remains to be tested. | Supported | XENON v2 p. 5 |
| b8 | Chapter 23: The XENON collaboration (2026) looked for radiation such a mechanism could produce and constrained particular model settings. | Not supported. "Such a mechanism" is a cooling mechanism. The search fitted the white-noise models without cooling. A replacement is proposed | XENON v2 pp. 1, 2 and 5 |

### The remark

| | Sentence | Verdict |
|---|---|---|
| r0 | (kind) shown, given the thesis, by the results cited; the collapse sentence cited (Carlesso and five coauthors) | Supported. The cited fact is that thermalizing collapse laws have been proposed (Carlesso §3, p. 7) |
| r1 | Assume the thesis. | Supported |
| r2 | By Proposition `spec:noisy`(a), entry into a closed YES set requires infinitely many YES states of the whole. | Supported. It is the contrapositive of (a): the thesis gives column sums of one, and a finite closed set then admits no entry |
| r3 | By Proposition `spec:quantum`(c) entry into a permanent YES subspace likewise rules out a finite-dimensional whole. | Supported with qualification. (c) also uses positivity and trace preservation, which the thesis leaves to the word "step" |
| r4 | For a fixed finite carrier of the reading, the outside must therefore have unbounded room: two finite factors give a finite product (finite dimension for a tensor product). | Supported with qualification. "Unbounded room" means infinitely many states, or infinite dimension, for the outside |
| r5 | The qualification about the carrier matters. | Supported, by r6 |
| r6 | The bilateral shift in Proposition `spec:quantum`(b) can have all its room in the carrier itself and an outside of dimension one. | Supported. The shift is unitary, so it keeps the identity, and (b) shows it entering YES |
| r7 | Where the whole step is one-to-one and the inside finish is fixed, Proposition `spec:outside-room` counts the outside finishes. | Supported. The hypotheses named are the proposition's own |
| r8 | Where the room is taken from a heat bath under the conditions of Theorem `spec:thermal-floor`, it costs at least k_BT per natural unit of the memory's entropy lost, on average. | Supported. It restates the theorem's inequality |
| r9 | What would contradict the thesis is a closed system whose step concentrates the even spread. | Supported with qualification. On infinitely many states there are other ways to break the thesis |
| r10 | For the proposed thermalizing collapse laws the test is whether the averaged dynamics changes the identity. | Supported with qualification. The law has to be taken as the law of an otherwise isolated system |
| r11 | In finite dimension convergence from the even mixture to a different thermal state suffices. | Supported, by the third sentence of `spec:cooling-test` |
| r12 | A preferred temperature alone does not, by Proposition `spec:cooling-test`. | Supported with qualification. The example is in the proof and not in the statement |
| r13 | An averaged equation fixing the evenly mixed state passes this particular test. | Supported |

No clause of the remark fails to follow. The four qualifications are
spelled out under D8.

## The calculations

The passage record names the function in the checker that tests each
one. The finite models use exact fractions.

### D1. Equation (2) sends the identity to zero

Carlesso and coauthors print, as Eq. (2) on page 2, the equation for the
state averaged over the noise:

$$\frac{d}{dt}\rho_t=-\frac{i}{\hbar}[H,\rho_t]
 +\int d^3x\,d^3y\;D(x-y)\,[M(x),[M(y),\rho_t]].$$

Here $M(x)$ is the mass density operator and $D$ the spatial correlation
of the noise. The CSL model takes
$D(x-y)=(\lambda/m_0^2)\exp(-|x-y|^2/4r_C^2)$ and the DP model takes
$D(x-y)=(G/\hbar)/|x-y|$. The text says both models are "described by
Eq. (1) with different choices of the correlator", and Eq. (2) is the
average of Eq. (1).

Write $G_c(X)=-\tfrac{i}{\hbar}[H,X]+c\int\!\!\int D(x-y)[M(x),[M(y),X]]$
for any number $c$. Put $X=I$. The identity commutes with $H$, so the
first term is zero. It commutes with $M(y)$, so the inner commutator is
zero, and the outer commutator of anything with zero is zero. Hence
$G_c(I)=0$ for every $c$, every $D$ and every choice of the operators
$M$, self-adjoint or not. Nothing about $\lambda$, $r_C$ or $R_0$ enters.

In a finite memory of dimension $d$ with an equation of this form, the
even mixture $I/d$ has zero derivative and stays where it is. On the
models' own space of square-integrable wave functions the identity has no
normalization. There the statement is $G_c(I)=0$.

"Commonly tested" is read as these two models with white noise and no
dissipation. They are the two the review covers ("two of the most
important collapse models", p. 1) and the two the XENON search tests
("two benchmark" models, p. 2). Versions with coloured noise were left
unexamined. Neither paper prints their averaged equation.

`csl_keeps_identity` checks $G_c(I)=0$ on a ring of four sites for point
masses, smeared masses and non-commuting operators, with $c=1$, $-1/2$
and $7/3$. It also checks that the equation is not empty: with
$c=-1/2$ the coherence between two neighbouring sites decays at rate 2.

### D2. The printed coefficient

Equation (1) on page 2 is the stochastic equation. With
$A(x)=M(x)-\langle M(x)\rangle_t$ it reads

$$d\psi_t=\Big[-\frac{i}{\hbar}H\,dt+\int d^3x\,A(x)\,dW_t(x)
 -\frac12\int d^3x\,d^3y\,D(x-y)A(x)A(y)\,dt\Big]\psi_t,$$

and the noise has $\mathbb E[dW_t(x)\,dW_t(y)]=D(x-y)\,dt$. By Itô's
rule $d(\psi\psi^*)=d\psi\,\psi^*+\psi\,d\psi^*+d\psi\,d\psi^*$. The terms
with one $dW$ have mean zero. With $\rho=\psi\psi^*$ the rest is

$$-\frac{i}{\hbar}[H,\rho]\,dt+\int\!\!\int D(x-y)\Big(A(x)\rho A(y)
 -\tfrac12A(x)A(y)\rho-\tfrac12\rho A(y)A(x)\Big)dt .$$

$D$ is symmetric, so the bracket sums to
$-\tfrac12\int\!\!\int D(x-y)[A(x),[A(y),\rho]]$. Subtracting a number
from $M$ does not change a commutator, so $A$ may be replaced by $M$. The
result is linear in $\rho$ and survives the average:

$$\frac{d}{dt}\rho_t=-\frac{i}{\hbar}[H,\rho_t]
 -\frac12\int\!\!\int D(x-y)[M(x),[M(y),\rho_t]].$$

Equation (2) in arXiv version 1 has $+1$ where this has $-\tfrac12$
(TeX line 140). With $+1$ a coherence between two positions would grow.
Smirne and Bassi's Eqs. (1) and (21) with $k=0$ agree with $-\tfrac12$.
The printed coefficient looks like a misprint. Whether the journal
version has it could not be checked. D1 holds for either coefficient, so
the reading in 108a does not depend on it.

`ito_average` checks the displayed identity on the ring for every pair of
matrix units, and checks that the printed coefficient makes the
neighbouring coherence grow at rate 4.

### D3. The jump of Ghirardi, Rimini and Weber

Carlesso and coauthors print no equation for the original GRW model. They
use its name only for the proposed rate. The rule is taken from Allori
and coauthors (TeX lines 175–207): the collapse operator is
$\Lambda_i(x)=(2\pi\sigma^2)^{-3/2}\exp(-(\hat Q_i-x)^2/2\sigma^2)$, a
jump with centre $x$ and label $i$ occurs at rate
$\lambda\langle\psi|\Lambda_i(x)\psi\rangle$, and it sends $\psi$ to
$\Lambda_i(x)^{1/2}\psi$ divided by its norm.

Average over the jumps. In time $dt$ the state $\psi\psi^*$ gains
$\lambda\,dt\sum_i\int dx\,\Lambda_i(x)^{1/2}\psi\psi^*\Lambda_i(x)^{1/2}$,
because the rate cancels the squared norm. It loses
$\lambda\,dt\sum_i\int dx\,\langle\psi|\Lambda_i(x)\psi\rangle\,\psi\psi^*
=N\lambda\,dt\,\psi\psi^*$, because $\int dx\,\Lambda_i(x)=I$. So

$$\frac{d}{dt}\rho=-\frac{i}{\hbar}[H,\rho]+\lambda\sum_{i=1}^N
 \Big(\int dx\,\Lambda_i(x)^{1/2}\rho\,\Lambda_i(x)^{1/2}-\rho\Big).$$

At $\rho=I$ each bracket is $\int dx\,\Lambda_i(x)-I=0$. This master
equation is derived here from the printed rule. It is not printed in
Allori and coauthors. The repository's
[earlier check](../../../frame/cooling.md#a-location-chosen-anywhere-in-space)
does the same integral in Lean.

`grw_keeps_identity` uses five sites with weights $4/9$, $7/9$, $4/9$,
whose squares sum to one.

### D4. The dissipative equation moves the identity

Smirne and Bassi's Eq. (25), page 5, is the averaged equation for one
free particle of mass $m$:

$$\frac{d}{dt}\rho=-\frac{i}{\hbar}\Big[\frac{\hat P^2}{2m},\rho\Big]
 +\frac{\gamma m^2}{(2\pi\hbar)^3m_0^2}\int dQ\,\Big(
 e^{\frac{i}{\hbar}Q\cdot\hat x}L(Q,\hat P)\,\rho\,L(Q,\hat P)
 e^{-\frac{i}{\hbar}Q\cdot\hat x}-\tfrac12\{L^2(Q,\hat P),\rho\}\Big),$$

with, as Eq. (26),

$$L(Q,\hat P)=\exp\Big(-\frac{r_C^2}{2\hbar^2}\,
 \big|(1+k)Q+2k\hat P\big|^2\Big),\qquad
 k=\frac{\hbar}{2mv_\eta r_C}\ \text{(Eq. (6))}.$$

The original model is $k=0$. Write $A_Q=e^{iQ\cdot\hat x/\hbar}L(Q,\hat P)$.
The first factor adds $Q$ to the momentum, so $A_Q|P\rangle=L(Q,P)|P+Q\rangle$.
Then

$$A_Q^*A_Q=L(Q,\hat P)^2,\qquad
 A_QA_Q^*=e^{\frac{i}{\hbar}Q\cdot\hat x}L(Q,\hat P)^2e^{-\frac{i}{\hbar}Q\cdot\hat x}
 =L(Q,\hat P-Q)^2 .$$

At $\rho=I$ the commutator vanishes and the bracket becomes
$A_QA_Q^*-A_Q^*A_Q$. Now

$$(1+k)Q+2k(P-Q)=(1-k)Q+2kP ,$$

so the two Gaussian integrals over $Q\in\mathbb R^3$ are, for $0\le k<1$
and every $P$,

$$\int dQ\,L(Q,P)^2=\Big(\frac{\pi\hbar^2}{r_C^2}\Big)^{3/2}\frac1{(1+k)^3},
\qquad
\int dQ\,L(Q,P-Q)^2=\Big(\frac{\pi\hbar^2}{r_C^2}\Big)^{3/2}\frac1{(1-k)^3}.$$

Each is a shifted Gaussian with the scale $1\pm k$ on $Q$. The shift
removes $P$ and the scale gives the inverse cube. With
$\lambda=\gamma/(4\pi r_C^2)^{3/2}$ (page 2) the prefactor is
$\frac{\gamma m^2}{(2\pi\hbar)^3m_0^2}(\pi\hbar^2/r_C^2)^{3/2}=\lambda m^2/m_0^2$.
Therefore

$$G(I)=\lambda\frac{m^2}{m_0^2}\Big[\frac1{(1-k)^3}-\frac1{(1+k)^3}\Big]\,I .$$

This is zero for $k=0$ and a positive multiple of the identity for
$0<k<1$. The total jump rate is $\Lambda=\lambda m^2/(m_0^2(1+k)^3)$, and
$G(I)=\Lambda\,[((1+k)/(1-k))^3-1]\,I$. That is the factor in the
repository's [momentum calculation](../../../frame/cooling.md#which-side-of-the-kick-carries-the-old-momentum),
now matched to the printed filter. For a nucleon and the paper's example
$v_\eta=10^5$ m/s the paper gives $k\approx3\times10^{-6}$ (page 6), so the
bracket is about $6k$. It is small and it is not zero.

All operators here are bounded, so applying the equation to $I$ is
defined. A multiple of the identity can be the image only in infinite
dimension, because a trace-preserving equation on a finite space sends
the identity to something of trace zero. The finite check therefore cuts
the momentum to a ladder $-n,\dots,n$ in one dimension and keeps the
printed filter. With $k=a/b$ the amplitude of a kick from $p$ to $p'$ is
$v^{((b+a)p'-(b-a)p)^2}$ for a fraction $v$. `dissipative_moves_identity`
checks that for $k=0$ the identity is fixed, and that for $k=1/3$,
$1/2$ and $2/5$ its image is diagonal, has trace zero, is positive at
zero momentum and negative at the top, and lowers the mean energy. It
also checks the ratio $(1+k)/(1-k)$ of the two one-dimensional integrals
by summation, the displayed identity of the filters, and the prefactor.

### D5. The thermal point

Take a state diagonal in momentum with density $w(P)$. It commutes with
the kinetic energy. Under Eq. (25) it stays diagonal, and

$$\frac{d}{dt}w(P')=c\int dP\,R(P\to P')\,w(P)-\Lambda\,w(P'),\qquad
 R(P\to P')=\exp\Big(-\frac{r_C^2}{\hbar^2}\big|(1+k)P'-(1-k)P\big|^2\Big),$$

with $c=\gamma m^2/((2\pi\hbar)^3m_0^2)$ and $\Lambda=c\int dP'\,R(P\to P')$.
The algebra

$$\big|(1+k)P'-(1-k)P\big|^2+4k|P|^2=\big|(1+k)P-(1-k)P'\big|^2+4k|P'|^2$$

holds because both sides equal $(1+k)^2(|P|^2+|P'|^2)-2(1-k^2)P\cdot P'$.
So with

$$w(P)=\exp\Big(-\frac{4k\,r_C^2}{\hbar^2}|P|^2\Big)$$

one has $R(P\to P')\,w(P)=R(P'\to P)\,w(P')$. Integrating over $P$ gives
$c\int dP\,R(P\to P')w(P)=w(P')\,c\int dP\,R(P'\to P)=\Lambda w(P')$, and
the derivative is zero. Comparing with $\exp(-|P|^2/2mk_BT)$:

$$k_BT=\frac{\hbar^2}{8kmr_C^2}=\frac{\hbar v_\eta}{4r_C},$$

which is the paper's Eq. (32). The mean kinetic energy
$\tfrac32k_BT=3\hbar^2/(16kmr_C^2)$ is its Eq. (31). The paper proves
relaxation of the mean energy (Eq. (28)) and states that the state
"equilibrates to the canonical Gibbs state" (page 6). Its appendix shows
stationarity for an alternative filter (A2) and asserts it for Eq. (26)
(page 10). It adds that the convergence theorems need a finite volume and
a cut-off on the momenta. The calculation above supplies the stationarity
for Eq. (26) directly. For (A2) the same balance holds, since the forward
exponent minus the backward one is $4k(|P+Q|^2-|P|^2)\,r_C^2/\hbar^2$.

Detailed balance is pairwise. It survives the cut to a finite ladder.
`thermal_point` checks that the weights $v^{8abp^2}$ are stationary on
the ladder for two values of $v$, that they differ from the even mixture,
and that from the even mixture the chi-square distance to them has a
negative derivative. So in the finite model the even mixture moves, and
it moves toward the thermal weights. A wrong temperature (exponent 6 in
place of 8) fails the check.

This is the finite-dimensional sense in which 108b is true. In the
model's own space there is no normalized even spread. What can be said
there is D4.

### D6. What the radiation search excluded

XENON version 2 sets $\lambda/r_C^2<3.0\times10^{-3}$ s⁻¹m⁻² at 90 per
cent confidence and $3.7\times10^{-3}$ at 95 per cent (pages 4 and 5),
for the Markovian model: "In the Markovian formulation, which is
investigated in this work, a white stochastic noise is assumed in time"
(page 2). The values it attributes to Ghirardi, Rimini and Weber are "on
the order of magnitude" $\lambda\simeq10^{-16}$ s⁻¹ and
$r_C\simeq10^{-7}$ m. For that pair
$\lambda/r_C^2=10^{-16}/10^{-14}=10^{-2}$ s⁻¹m⁻², which is 2.7 times the
95 per cent limit. The paper puts the pair 9.1σ from the best fit and
says this "allows to experimentally exclude CSL model parameter values in
the range originally proposed by GRW" (page 4). The summary limits the
statement to "a white noise field" (page 5).

The abstract changed between versions. Version 1: "The original values
proposed for the strength and the correlation length of the continuous
spontaneous localization model are excluded experimentally for the first
time." Version 2: "For the strength and correlation length of the
continuous spontaneous localization model, values in the originally
proposed parameter ranges are experimentally excluded for the first
time." The book quotes the closing words of version 2 and gives them
the subject of version 1.

The narrower subject matters. Smirne and Bassi write (page 2) that for
CSL "the originally proposed values are" $r_C=10^{-7}$ m and
$\gamma=10^{-30}$ cm³s⁻¹, and that these give
$\lambda=\gamma/(4\pi r_C^2)^{3/2}\approx2.2\times10^{-17}$ s⁻¹. Their
$\lambda$ is the one in the XENON rate formula. Their heating rate
$3\hbar^2\lambda m/(4m_0^2r_C^2)$ is Eq. (3) of Carlesso and coauthors,
and the XENON formula (S1) has the prefactor of that paper's Eq. (6). At $r_C=10^{-7}$ m the limit is
$\lambda<3.0\times10^{-17}$ s⁻¹. The rate $2.2\times10^{-17}$ s⁻¹ is
below it. The 1990 CSL paper itself was not read. On Smirne and Bassi's
figures, the search excludes the pair of Ghirardi, Rimini and Weber and
does not exclude the rate first proposed with the CSL model.

`xenon_arithmetic` checks the three comparisons.

### D7. What a rate can tell

A predicted heating or emission rate is the expectation of an operator in
the average state. Carlesso and coauthors say Eq. (2) is the one "easier
to solve when computing the evolution of expectation values of operators"
(page 2). Smirne and Bassi write it as $O(t)=\mathrm{tr}\{\hat O\hat\rho(t)\}$
with $\hat\rho(t)$ the average (Eqs. (18)–(20)). The XENON signal model
depends on the state only through that rate.

Different rules for single outcomes share one average. Take the two
filters of Chapter 20, $K_1=\mathrm{diag}(2,1)/\sqrt5$ and
$K_2=\mathrm{diag}(1,2)/\sqrt5$, and mix them with a rotation:
$K_1'=\tfrac35K_1+\tfrac45K_2$, $K_2'=-\tfrac45K_1+\tfrac35K_2$. Then
$\sum_iK_i'\rho K_i'^*=\sum_iK_i\rho K_i^*$ for every $\rho$, while the
states after a single outcome differ. Any quantity computed from the
average is the same for both rules. So a measured rate fixes the average
equation and its parameters. It does not say which outcome occurred in a
run, or what was kept of it.

That is the content of the third sentence of 108a. It is the author's
inference. Neither paper speaks of a fee or of single outcomes.
`same_average_different_outcomes` checks the example and the weights
$4/10$, $1/10$ printed in Chapter 21.

### D8. Reading the remark

*r2.* `spec:noisy`(a) says: if every column of the table sums to one and
$Y$ is finite and closed, no state outside $Y$ steps into $Y$. The thesis
gives the column sums on a countable set. So a closed $Y$ that is entered
is infinite. The statement is about one step, and an entry at some step
is an entry in one step.

*r3.* `spec:quantum`(c) is stated for finite dimension and for a
positive, trace-preserving map that keeps the identity and keeps states
supported in $Y$ supported in $Y$. Its conclusion is that states
supported in $Y^\perp$ stay there. In fact more follows from the same
hypotheses. Let $\Phi^*$ be the dual map. It is positive and keeps the
identity, so $0\le\Phi^*(P_Y)\le I$. Its expectation is one on every unit
vector of $Y$ and zero on every unit vector of $Y^\perp$. Hence
$\Phi^*(P_Y)=P_Y$, and the YES weight of every state is conserved. No
state enters, whether or not it started in $Y^\perp$. A permanent YES
subspace that is entered therefore needs infinite dimension.

*r4.* If the carrier has finitely many states and so has the outside,
their product is finite, and the dimension of a tensor product is the
product of the dimensions. With r2 and r3 the outside is infinite. The
step assumes the whole is the carrier together with the outside and that
YES is closed exactly. With a leak the bound is the finite one of
Corollary `spec:leaky-answer`.

*r6.* On $\ell^2(\mathbb Z)$ the shift $Ue_n=e_{n+1}$ is unitary. A
unitary step keeps the identity, so the thesis holds for it. It maps the
span of $e_n$, $n\ge1$, into itself and sends $e_0$ into it. Take the
carrier to be $\ell^2(\mathbb Z)$ and the outside to be one-dimensional.

*r9.* On finitely many states a table that breaks the column rule makes
the even spread lumpier (`spec:noisy`(b)). In finite dimension a
trace-preserving map that changes the identity lowers the entropy of the
even mixture, which is the only state of greatest entropy. So there the
sentence describes every way of breaking the thesis. On infinitely many
states it describes one way. The one-sided shift $n\mapsto n+1$ on
$0,1,2,\dots$ is one-to-one, leaves place 0 with column sum zero, and
concentrates nothing. The thesis says as much: a one-to-one step on
countably many states keeps the even spread exactly when it is onto.

*r10.* The thesis speaks of a system "taken together with everything it
interacts with". Carlesso and coauthors describe the dissipative
extension as acting on "an otherwise isolated system" (page 7), and that
is the reading under which the test applies. Smirne and Bassi note the
other reading: if the noise is "a real physical field filling space", the
energy "can be ascribed to an energy exchange with the noise field" (page
6). On that reading the averaged equation describes an open system and
tests nothing about the thesis. For Eqs. (25)–(26) the answer to the test
is D4.

*r11.* The third sentence of `spec:cooling-test`: if the iterates of the
even mixture tend to another state, one step already moves it. For a
continuous-time equation apply it to the map for a fixed time.

*r12.* The example is the last paragraph of the proof of
`spec:cooling-test` ("the thermal state itself is uniform, as for equal
energies") and the opening of [cooling.md](../../../frame/cooling.md).
The statement of the proposition does not contain it.

`remark_examples` checks the two shifts on a window, a reset on two
levels that enters YES and changes the identity, and the product count.

## Every mismatch found

1. **Row 108a, last sentence, and Chapter 21.** The XENON sentence is
   about "values in the originally proposed parameter ranges" and about
   white noise. The row says "the originally proposed settings" and
   drops the noise condition. Chapter 21 joins the quoted words to a
   subject the paper does not use (D6).
2. **The rate first proposed with CSL.** On Smirne and Bassi's figures it
   is $2.2\times10^{-17}$ s⁻¹, below the XENON limit of
   $3.0\times10^{-17}$ s⁻¹ at $10^{-7}$ m. The excluded pair is the one
   attributed to Ghirardi, Rimini and Weber (D6).
3. **Row 108a, third sentence.** It is the author's inference and the
   attribution column marks only the first sentence as a reading (D7).
4. **Row 108b, second sentence.** Its equation is in Smirne and Bassi.
   Carlesso and coauthors print none, and the Sources have no entry for
   Smirne and Bassi (D4, D5).
5. **Chapter 23, the row for Chapter 21.** It says the XENON search
   "looked for radiation such a mechanism could produce", after a
   sentence about mechanisms that cool. The search fitted the Markovian
   models without dissipation.
6. **Equation (2) of Carlesso and coauthors, arXiv version 1.** The
   coefficient is printed as $+1$. Equation (1) gives $-\tfrac12$ (D2).
   This is a finding about the source. It does not affect the row.
7. **"Carlesso and five coauthors' equation".** That equation covers CSL
   and DP. It does not cover the original jump model, whose rule is
   quoted in the book from Allori and coauthors (D3).
8. **Row 108b, "cool".** The source says "thermalizes". A system colder
   than the model's temperature is warmed.
9. **Row 108b, "still allows".** The search set no limit for dissipative
   or coloured models. The paper says the range "remains to be probed".
10. **The Sources entry for the XENON paper** names no arXiv version. Its
    first quotation agrees with version 2 only.
11. **The remark.** Two sentences are narrower in scope than they read:
    r9 on infinitely many states and r12 on where the example is. One
    needs its premise said: r10 on the closed system.

Left unexamined: collapse models with coloured noise, the three journal
texts named above, and the 1990 CSL paper.

## Proposed corrections

The checker accepts each sentence either as printed or as replaced here.
While a replacement is open it reports the row as awaiting corrections.
The texts are given exactly, in the form of the TeX source.

**108a, last sentence** (proof map and ledger). Replace

```
The XENON team reports that its radiation search rules out the originally proposed settings of the continuous spontaneous localization model
```

with

```
The XENON team reports that, for the white-noise version of the continuous spontaneous localization model, its radiation search rules out the strength and length Ghirardi, Rimini and Weber proposed
```

**108a, attribution.** Replace

```
cited (Carlesso and five coauthors; the XENON collaboration); that their averaged equations keep the even spread is my reading of Carlesso and five coauthors' equation
```

with

```
cited (Carlesso and five coauthors; the XENON collaboration); that their averaged equations keep the even spread, and that the signal says nothing about a single outcome, are my readings of Carlesso and five coauthors' equations
```

**Chapter 21.** Replace

```
The team reports that the settings originally proposed for this model ``are experimentally excluded for the first time.''
```

with

```
The team reports that, for this model's strength and length, ``values in the originally proposed parameter ranges are experimentally excluded for the first time.'' The search assumed white noise. The excluded pair is the one Ghirardi, Rimini and Weber proposed.
```

**108b, attribution.** Replace

```
cited (Carlesso and five coauthors; the XENON collaboration); the reading is mine
```

with

```
cited (Carlesso and five coauthors; Smirne and Bassi; the XENON collaboration); that the cooling equation moves the identity is my reading of Smirne and Bassi's master equation
```

**Sources, new entry.**

```
\noindent Andrea Smirne and Angelo Bassi (2015). Dissipative Continuous Spontaneous Localization (CSL) model. Scientific Reports 5, 12518. \href{https://arxiv.org/abs/1408.6446}{arXiv: 1408.6446}, version 2. Equations (25) and (26) give the averaged equation for one free particle and equation (32) gives the temperature. With the dissipation constant above zero the equation changes the identity.
```

**Chapter 23, the row for Chapter 21.** Replace

```
The XENON collaboration (2026) looked for radiation such a mechanism could produce and constrained particular model settings.
```

with

```
The XENON collaboration (2026) looked for radiation the white-noise models without cooling would produce and constrained their settings. It reports that a wider range remains to be probed for cooling versions.
```

Two further changes are suggested and are not required by the checker.
In the Sources entry for the XENON paper, name version 2 and quote the
subject with the verb: for the strength and length of the CSL model,
"values in the originally proposed parameter ranges are experimentally
excluded for the first time". In 108b, "still leaves a wider range of
settings to be probed for such models" is closer to the paper than
"still allows".

## Recheck

From the repository root:

```
python3 research/papers/reviews/collapse_models/verify.py
python3 research/papers/reviews/collapse_models/verify.py --online
python3 -m pytest -q tests/test_collapse_models_review.py
```

The first command checks the record, the calculations and the match
against the current text. It prints an obligation's identifier on a line
of its own once every sentence under it stands in a form the review
accepts. It names the open corrections otherwise. If a row, the remark or
a statement the remark cites has changed in any other way it stops with
"Revisit the reading". The second command also fetches the five arXiv
source archives and compares every TeX file read with its digest and
every fragment with its line. The tests include changes to the record,
the text and the calculations that must be refused.
