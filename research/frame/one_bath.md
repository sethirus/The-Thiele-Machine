# What must come back after one round?

Claim 116b compares a reusable tape square with an engine drawing work
from a single bath. The [tape proof](../../monograph/checks/ch23_wiping.v)
counts distinct states. The [engine proof](OneBath.v) uses a probability
law. Getting one fresh square does not specify a heat or work value.

Let A be a finite engine including its controls, R the work receiver
and B a finite Gibbs bath at positive temperature. Initially B is
independent of AR. Allow any joint distribution of AR. The whole step
is doubly stochastic. The engine returns to its starting marginal.
Assume the same additive energy levels at the endpoints and conservation
of mean energy, with no other work source. Write Δ for final minus initial
and use natural logarithms.

The Chapter 20 heat bound applied to AR says
ΔE(B) ≥ −kT ΔH(AR). The restored engine gives ΔE(R) = −ΔE(B).
Expanding joint entropy and cancelling the engine entropy gives

    ΔE(R) ≤ kT [ΔH(R) + I_initial(A;R) − I_final(A;R)].

This is `cycle_budget`. With an independent start, subadditivity gives
ΔE(R) ≤ kT ΔH(R). The corollary `no_work` rules out a positive gain
if the receiver's entropy does not increase. Final correlations are
allowed. The statement is about means. It makes no claim that every
fluctuation has the same sign.

## What if only the separate distributions are checked?

Use three bits. The two engine states have equal energy. Both the
receiver and bath have levels 0 and ln 2 in units where kT = 1.
Start AR at 00 with probability 3/5 and 11 with probability 2/5.
The independent bath is excited with probability 1/3. Swap R and B
when A is zero. This is an energy-preserving involution.

The engine bit never moves. The chance of an excited receiver goes
from 2/5 to 3/5, so its entropy stays fixed and its mean energy
increases by (ln 2)/5. The receiver and engine now disagree with
probability 1/5. Reusing that pair as if it were the original supply
would be a mistake. This is the example in `Correlated.use_correlation`.

Run `python research/frame/check_one_bath.py` for a fresh Coq build,
assumption reports and recursive kernel check. The real proofs use
the standard real-number and classical assumptions listed in the
script. Run `python -m pytest -q tests/test_one_bath.py` for a second
calculation over all 96 energy-preserving permutations and all 56
initial AR distributions on the fifths grid at this temperature.

The historical attributions in 116b still require source review.
