# The escape-rate claim, 103

Run `python research/frame/record_sources/escape.py --online` from the
root. The [three source records](escape.json) give the exact revisions
and lines. Local replay reads those records and checks [Escape.lean](../Escape.lean)
with the book's pinned Lean environment.

## What is being estimated?

A classical particle fluctuates in a smooth one-dimensional potential U.
Write γ > 0 for friction, β = 1/(k_B T) > 0 and D = 1/(βγ). Use the
overdamped approximation. Let a be a nondegenerate well minimum and b a
nondegenerate barrier maximum. The exit being estimated runs from the
well to **beyond** the crest. Write A = U″(a) > 0 and B = −U″(b) > 0.

Friedrich and Wolba, lines 1636–1678, assume q = β(U(b) − U(a)) ≫ 1.
Their estimated mean time on line 1669 is 2π√(τ_a τ_b) exp(q), with
τ_a = γ/A and τ_b = γ/B. Its reciprocal is

    k ≈ √(AB) / (2πγ) exp(−q).

Line 1675 displays only the exponential dependence. Curvature and
friction matter for a rate with units of inverse time. With them fixed,
k(q+1)/k(q) = 1/e in this approximation. The sign and limiting value
are separate results in Lean. A positive real can round to machine
zero. No lower bound uniform in q follows. Even in an exponential
waiting model the probability of exit by time t is 1 − exp(−kt),
distinct from the rate k.

As a coefficient check, Papapicco, Smith and Donovan, lines 178–210,
take unit mobility and U(x) = μx + x³/3 with μ < 0. Put u = √(−μ).
The minimum at u and the crest at −u give A = B = 2u and barrier
4u³/3. Substitution gives u/π times exp(−4u³/(3D)), as on line 210.
There is a boundary convention to watch. Line 197 stops at the crest.
The full Gaussian prefactor for passage beyond the maximum cannot
automatically be used for first hitting the maximum itself. Cutting the
outer Gaussian at its midpoint halves its leading contribution to the
mean. This example only checks algebra and sign.

## A check independent of the high-barrier expansion

For a reflecting left wall l and an absorbing right endpoint r, suppose
the mean time m obeys the backward equation D m″ − U′m′/γ = −1, with
m′(l) = 0 and m(r) = 0. Write v = m′. Multiplying by exp(−βU)/D gives

    (v exp(−βU))′ = (v′ − β U′ v) exp(−βU) = −exp(−βU)/D.

The middle expression on line 1619 of the notes drops U′. Differentiating
the product recovers it directly from line 1613. Integration from l to y
then x to r gives

    m(x) = (1/D) ∫[x,r] exp(βU(y)) ∫[l,y] exp(−βU(z)) dz dy.

The notes instead integrate from minus infinity on line 1631. A finite
reflecting wall avoids any tail-integrability assumption. For continuous
real U, D > 0 and l ≤ x < r, Lean proves that the integral defines a
finite positive real and that its reciprocal is positive. It checks
continuity and interval integrability before using the sign of the
integrands. It does not prove the diffusion model from microscopic
physics, or that every warm device follows it. A disconnected state
space, vanishing noise, a degenerate extremum or a different boundary
condition calls for a separate analysis.

## Source boundary

The bibliographic record in Boettiger's repository verifies Kramers's
author, year, title, journal, volume, issue, pages and DOI. It is used
only for those fields. The lecture notes and manuscript supply the
named rate and conventions. The original Freiburg scan and its
Internet Archive capture both returned HTTP 403, including on retry.
SOURCES still needs the quoted English wording, equations 17 and 25,
and the original unit and page locators. No numerical lifetime of a
real device is claimed here.
