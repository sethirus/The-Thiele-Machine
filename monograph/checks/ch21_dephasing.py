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
part is kept with chance q, on every coverage count over 2 to 4 parts.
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
print('failures:', len(fails))
for f_ in fails[:10]: print(f_)
