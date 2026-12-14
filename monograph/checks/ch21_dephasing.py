"""Checks of chapter twenty-one's bound on how long a noisy quantum memory keeps.

A memory of n qubits sits beside a reference it never touches.  Each tick, every qubit of
the memory is dephased with chance p.  Checked in order, on random states of the memory
and the reference together (1 to 3 qubits, a reference with 1 to 3 states, noise from 0.01
to 0.95): one tick of noise raises the entropy by at least twice the smaller of p and
1 - p, times the coherence, where the coherence is how much the entropy would rise if every
qubit were dephased completely; with the constant 2p alone the claim fails once p passes
one half, which is why the smaller of the two is used; no tick takes less than 4p(1 - p)
of the coherence, the share the chapter states, which is the same for p and 1 - p; on one
quantum bit with a reference, washing the phase out and then comparing back costs at least
as much as the other way round, the inequality that share rests on; and the averaging step behind it,
that a quantity with diminishing returns keeps at least a share q of its whole when each
part is kept with chance q, on every coverage count over 2 to 4 parts.  Last, the ceiling read
as a count of fresh paper: a blank qubit set to 0 comes through the noise unchanged whatever
it sits beside; wiping a qubit is trading it for a blank and dropping the old one; and for
whole numbers of qubits, blanks and ticks the count of blanks is the ceiling for the bigger
machine solved for the blanks. At one hit in a hundred, each sheet adds 2401/99
ticks to the unrounded ceiling for a perfect return. For score F above one half,
divide that increment by 1 - h(F), with h the binary entropy in bits. This counts
what the ceiling permits. It does not promise a circuit that lasts that long.
"""
from itertools import product
import numpy as np
rng = np.random.default_rng(21)
fails = []
def ent(r):
    w = np.linalg.eigvalsh(r); w = w[w > 1e-14]; return float(-(w * np.log2(w)).sum())
def rand_state(d, rank):
    g = rng.normal(size=(d, rank)) + 1j * rng.normal(size=(d, rank)); r = g @ g.conj().T
    return r / np.trace(r).real
Z, I2 = np.diag([1.0, -1.0]), np.eye(2)
def on(q, n, dR):
    out = np.eye(dR)
    for i in range(n): out = np.kron(out, Z if i == q else I2)
    return out
def noise(r, n, dR, p):
    for q in range(n):
        Zq = on(q, n, dR); r = (1 - p) * r + p * Zq @ r @ Zq
    return r
# 1 and 2. one tick of noise against the coherence
beyond_half_breaks_2p = False
below_the_search_share = []
for n in (1, 2, 3):
    for dR in (1, 2, 3):
        d = dR * 2 ** n
        for p in (0.01, 0.1, 0.25, 0.4, 0.5, 0.6, 0.8, 0.95):
            for _ in range(40):
                r = rand_state(d, int(rng.integers(1, d + 1)))
                C = ent(noise(r, n, dR, 0.5)) - ent(r)
                dS = ent(noise(r, n, dR, p)) - ent(r)
                if C > 1e-9:
                    if dS < 2 * min(p, 1 - p) * C * (1 - 1e-7): fails.append(('1', n, dR, p))
                    if p > 0.5 and dS < 2 * p * C * (1 - 1e-7): beyond_half_breaks_2p = True
                    if C > 1e-6 and dS < 4 * p * (1 - p) * C * (1 - 1e-6): below_the_search_share.append((n, dR, p))
# the inequality the share rests on: D(Pi rho || rho) >= D(rho || Pi rho), one qubit with a reference
def relent(a, b):
    wa, va = np.linalg.eigh(a); wb, vb = np.linalg.eigh(b)
    la = np.where(wa > 1e-15, np.log2(np.clip(wa, 1e-300, None)), 0.0)
    lb = np.log2(np.clip(wb, 1e-300, None))
    return float(np.real(np.trace(a @ (va @ np.diag(la) @ va.conj().T) - a @ (vb @ np.diag(lb) @ vb.conj().T))))
for dR in (1, 2, 3):
    for _ in range(60):
        r = rand_state(2 * dR, 2 * dR)
        pr = noise(r, 1, dR, 0.5)
        if relent(pr, r) < relent(r, pr) - 1e-9: fails.append(('reverse', dR))
if below_the_search_share: fails.append(('a tick took less than 4p(1-p) of the coherence', below_the_search_share[:3]))
if not beyond_half_breaks_2p: fails.append('2: the plain constant 2p was never broken past one half')
# 3. the averaging step, on coverage counts (which have diminishing returns)
for n in (2, 3, 4):
    for _ in range(60):
        covers = [set(rng.choice(6, size=int(rng.integers(1, 4)), replace=False).tolist()) for _ in range(n)]
        f = lambda J: len(set().union(*[covers[i] for i in range(n) if J[i]])) if any(J) else 0
        for q in (0.0, 0.2, 0.5, 0.8, 1.0):
            avg = sum(np.prod([q if b else 1 - q for b in J]) * f(J) for J in product((0, 1), repeat=n))
            if avg < q * f((1,) * n) - 1e-9: fails.append(('3', n, q))
# 4. the ceiling read as a count of fresh paper
from fractions import Fraction
ket0 = np.diag([1.0, 0.0])
def ptrace_qubit(r, q, n, dR):
    # drop qubit q of n from a state on the reference and n qubits
    dims = [dR] + [2] * n
    t = r.reshape(dims + dims)
    t = np.trace(t, axis1=1 + q, axis2=1 + q + len(dims))
    d = dR * 2 ** (n - 1)
    return t.reshape(d, d)
for n in (1, 2):
    for dR in (1, 2):
        d = dR * 2 ** n
        for p in (0.01, 0.25, 0.6):
            for _ in range(20):
                r = rand_state(d, int(rng.integers(1, d + 1)))
                # a blank beside the machine comes through a tick unchanged, and so does the rest
                both = noise(np.kron(r, ket0), n + 1, dR, p)
                if np.abs(both - np.kron(noise(r, n, dR, p), ket0)).max() > 1e-12: fails.append(('4 blank', n, dR, p))
        for _ in range(20):
            r = rand_state(d, int(rng.integers(1, d + 1)))
            # wipe the last qubit: swap it with a blank, drop the old one
            dims = [dR] + [2] * (n + 1)
            t = np.kron(r, ket0).reshape(dims + dims)
            k = len(dims)
            t = np.swapaxes(np.swapaxes(t, k - 2, k - 1), 2 * k - 2, 2 * k - 1)
            swapped = t.reshape(d * 2, d * 2)
            wiped = ptrace_qubit(swapped, n, n + 1, dR)
            if np.abs(wiped - np.kron(ptrace_qubit(r, n - 1, n, dR), ket0)).max() > 1e-12: fails.append(('4 wipe', n, dR))
for pn, pd in ((1, 100), (1, 10), (1, 4), (3, 5)):
    p = Fraction(pn, pd)
    keep = (1 - 2 * p) ** 2
    loss = 4 * p * (1 - p)
    if p == Fraction(1, 100) and keep / loss != Fraction(2401, 99):
        fails.append('4 rate')
    # L = 1 - h(F). Check perfect return and non-unit reserves separately.
    # Use the two sides of the printed bound, including both sides of the last tick.
    for L in (Fraction(1), Fraction(1, 2), Fraction(1, 10)):
        charge = loss * L / keep
        for n, extra in product(range(6), range(8)):
            capacity = n + extra + 1
            last = capacity // charge
            for T in (*range(400), last, last + 1):
                under_the_ceiling = T * charge.numerator <= capacity * charge.denominator
                enough_sheets = extra >= (loss * T * L - keep * (n + 1)) / keep
                if under_the_ceiling != enough_sheets:
                    fails.append(('4 count', p, L, n, extra, T))
# Three independent two-coin shakes, with a sign flip only on double heads.
flip_counts = {}
washed_trials = 0
for gates in product((0, 1), repeat=3):
    for signs in product((0, 1), repeat=3):
        flips = tuple(gate * sign for gate, sign in zip(gates, signs))
        flip_counts[flips] = flip_counts.get(flips, 0) + 1
        if all(gates):
            washed_trials += 1
for flips, count in flip_counts.items():
    hits = sum(flips)
    if Fraction(count, 64) != Fraction(1, 4)**hits * Fraction(3, 4)**(3 - hits):
        fails.append(('two-coin noise', flips))
washed_weight = Fraction(washed_trials, 64)
if washed_weight != Fraction(1, 8) or 1 - washed_weight / 2 != Fraction(15, 16):
    fails.append('three-bit pair-test ceiling')
print('failures:', len(fails))
for f_ in fails[:10]: print(f_)
