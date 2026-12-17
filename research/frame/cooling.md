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

## What is still owed

This finite calculation does not verify an unbounded generator. A
normalized identity does not exist in infinite dimension. An operator
test there must specify the space, the extension to the identity, and
the picture used. A trace-preserving map's adjoint always fixes the
identity. The state map is the one at issue. Check the actual operators,
rates, temperature and noise assumptions for each cited model. Compare
the experimental bounds at the same parameter values as the original
proposal. These remain under 108a, 108b, SOURCES and the consequences
remark. A reduced memory alone does not settle WORLD.

Run `python research/frame/check_cooling.py` from the repository root.
