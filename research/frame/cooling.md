# Which step changes an even mixture?

At 0763f90 the last sentence of the consequences remark classified
thermalizing collapse laws by the presence of a temperature parameter.
That inference needs another hypothesis. For instance, send every state
of a two-level system of equal energies to its Gibbs state. For every
finite positive temperature the state prepared is I/2. This is a channel
with a unique thermal attractor that preserves the identity. Conversely,
a unitary swap lowers the energy of an initially excited two-level system
with a positive gap while leaving I/2 fixed. Measure the average step
starting from the even mixture itself.

[Cooling](Cooling.lean) checks the algebra. In the generator take H to
include the Hamiltonian's scalar coefficient and take each b to be the
adjoint of its a. The commutator with I vanishes and the remaining
terms sum to the sum of the jump commutators. For a finite instrument
with diagonal real filters, completeness and normality give the same
conclusion for the averaged channel. Normality is sufficient. Opposite
off-diagonal jumps with equal rates also cancel in the sum, despite
neither jump being normal. For rates 1 up and 3 down the initial
derivative at one half is −1 and the stationary population is 1/4.

The limit proof needs a single fixed map. The quantitative bound uses
nonexpansion. [The replay](check_cooling.py) tests equality at every
deadline up to absorption for the downward shift on 2 through 32 states
with total variation distance. In dimension d, after n steps up to d−1
the bottom holds (n+1)/d, each of the remaining d−1−n occupied states
holds 1/d, and the distance to absorption is (d−1−n)/d. Each step
uses exactly the initial 1/d of displacement.

## A location chosen anywhere in space

One can check a continuous set of possible locations directly. Consider
the jump in the [GRW rule, lines 175–207](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/quant-ph-0603027/bmgrw.tex#L175-L207)
of Allori, Goldstein, Tumulka and Zanghì. Fix the particle label. At
configuration $u$ its position is $q(u)$. Write $b=1/(2\sigma^2)$ with
$\sigma>0$. The weight for centre $x$ is

$$g_x(u)=(b/\pi)^{3/2}\exp(-b\|x-q(u)\|^2).$$

Let $K_x$ multiply a wave function by $\sqrt{g_x}$. The probability
density for the centre is $\|K_x\psi\|^2$. In the average of the
normalized output projectors this weight cancels their denominator,
with zero contribution from zero weight. The resulting state map is
$A\mapsto\int K_x A K_x^*\,dx$.

Does that map fix the identity? The order of the factors matters.
Here $K_x$ is bounded and self-adjoint because the multiplier is real
and bounded. For every square-integrable test vector,

$$\int \langle\psi,K_x I K_x^*\psi\rangle\,dx
 =\int\!\int g_x(u)\|\psi(u)\|^2\,d\mu(u)\,dx
 =\|\psi\|^2.$$

This defines the average at the identity as a weak integral. For a
bounded operator the mixed matrix elements are absolutely integrable
by Cauchy–Schwarz and the displayed norm identity. Polarization gives
the identity operator back. Trace preservation alone would put the
adjoint on the other side and would leave this question unanswered.

Lean checks the scalar integral on the line and in three dimensions,
the exchange of the two nonnegative integrals, and the norm identity
for the actual square-root multiplier (`averagedFilter`). It permits
any measurable position map on an s-finite configuration space and
measurable squared norms, including complex wave functions viewed as a
real normed space. The operator interpretation above is on paper.
Averaging over particle labels with fixed probabilities and composing
with unitary evolution both preserve the identity. A centre selected
and kept as a record is a different experiment.

## Which side of the kick carries the old momentum?

Take a particle with three momentum coordinates. A kick adds a vector
$Q$ to its old momentum $p$. Give $Q$ probability density $g(Q+cp)$,
where $g$ is a normalized nonnegative density, for example the Gaussian
above centred at zero. Equivalently, choose $Z$ with density $g$ and
send $p$ to $(1-c)p+Z$. With $c=0$ this only adds noise. With $c=1/2$
two starts that get the same $Z$ end up half as far apart in each
coordinate.

Here is a test of the state map. Let $w$ be any nonnegative test
function of integral one. It can be the squared modulus of a unit
wave function. Write $p$ for the momentum at the point of testing.
A filter multiplies by $\sqrt{g(Q+cp)}$ before moving the momentum.
For the operator interpretation take $g$ bounded. If $K_Q$ is this
filter followed by translation, averaging $K_Q^* K_Q$ tests trace
preservation. Averaging $K_Q K_Q^*$ tests the identity on the state
side. In the second product the filter saw momentum $p-Q$.

For $c\ne1$ the two weak tests give

$$
\begin{aligned}
\int dQ\int dp\; g(Q+cp)w(p)&=1,\\
\int dQ\int dp\; g(Q+c(p-Q))w(p)&=|1-c|^{-3}.
\end{aligned}
$$

Exchange the two nonnegative integrals. In the first integral translate
$Q$. In the second translate and rescale it, since the argument of
$g$ is $(1-c)Q+cp$. The volume factor is the inverse cube of the
absolute scale. With no damping both tests give one. With half the
momentum retained they give one and eight. The eight describes
concentration of the initially constant density. Probability stays
normalized for every normalized input. There is no uniform probability
law on all of momentum space.

[Cooling.kickOrders](Cooling.lean) checks both integrals, including the
Jacobian. The proof covers expanding and reflected scales as well.
`kickContrast` proves strict concentration for $0<c<1$, and `halfKick`
checks the Gaussian example. For a density written with argument
$(1+k)Q+2kp$ and normalization $(1+k)^3$, absorb the positive scale
$1+k$ into $g$ and set $c=2k/(1+k)$. For $0<k<1$ the factor becomes
$((1+k)/(1-k))^3$. The singular case $c=1$ is excluded. These
calculations concern one specified family of kicks. Matching a cited
collapse generator requires checking the actual filter, coefficients,
rate and any terms coupling different particles.

## What is still owed

The single GRW jump leaves the continuous spontaneous localization
generator and its dissipative variants to be checked separately. A
normalized identity does not exist in infinite dimension. An operator
test there must specify the space, the extension to the identity, and
the picture used. A trace-preserving map's adjoint always fixes the
identity. The state map is the one at issue. Check the actual operators,
rates, temperature and noise assumptions for each cited model. Compare
the experimental bounds at the same parameter values as the original
proposal. These remain under 108a, 108b, SOURCES and the consequences
remark. A reduced memory alone does not settle WORLD.

Run `python research/frame/check_cooling.py` from the repository root.
