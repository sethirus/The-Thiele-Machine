"""Finite checks for the sealed dephasing comparison. None checks an asymptotic theorem.

Everything here is a density-matrix calculation on one reference qubit R and
n box qubits Q, written without reference to the Lean files. It answers four
narrow questions.

1. Do explicit protocols ever beat the explicit linear ceiling
   (1-a) T (1-h2(F)) <= a (n+1), a = (1-2p)^2?
2. Does the block majority construction reach the score its guarantee states?
3. How large are the constants in the n/ln n ceiling, read off the Lean
   definitions Uniform.K, Joined.B, Joined.A and Joined.slope?
4. How do the two success criteria, a Bell test and distance from
   separable states, relate on small examples?
"""
import argparse
from itertools import product
from math import comb, log, log2, sqrt

import numpy as np

TOL = 1e-9


# ---------------------------------------------------------------- formulas

def h2(f):
    return 0.0 if f in (0.0, 1.0) else -f*log2(f) - (1-f)*log2(1-f)


def linear_ceiling(n, p, f):
    """Largest real T allowed by (1-a) T (1-h2(F)) <= a (n+1)."""
    a = (1-2*p)**2
    return a*(n+1)/((1-a)*(1-h2(f)))


def cubic_time(n, p, eps):
    """T of Theorem 5.2 in arXiv:1301.1995v1, as printed."""
    return log(2)*n**3/(8*p*(1-p)*eps**2)


def majority_failure(p, l):
    """Chance that more than half of l independent flips occur, l odd."""
    return sum(comb(l, k)*p**k*(1-p)**(l-k) for k in range((l+1)//2, l+1))


def lean_constants(p, delta):
    """The constants of Lifetime.order, in natural logarithms.

    Uniform.s, g, K; Joined.B, A, slope; Majority.base, rate. The ceiling
    t <= C n/ln n is proved for ln n >= -4 ln(2A), the floor for n >= N_low.
    """
    s = (1 + (1-2*p))/2
    g = 1 - (1-2*p)**2/s**2
    K = (4*s**2 + (s - log(1-s)))/g
    B = 8*(4/delta)*K/delta
    ln2A = log(delta) - (B + 4/delta)*log(2)
    slope = B/(1-(1-2*p)**2)*log(2)
    C = max(2.0, 8*slope)
    rate = 2/(-log(2*sqrt(p*(1-p)))) + 3
    c = 1/(2*rate)
    return dict(K=K, B=B, log2_A=(ln2A - log(2))/log(2), slope=slope, C=C, c=c,
                log2_n_ceiling_starts=-4*ln2A/log(2),
                # C n/ln n drops below the linear ceiling once ln n exceeds this
                ln_n_beats_linear=C/linear_ceiling(0, p, 0.5+delta))


# ------------------------------------------------------- exact small boxes

def popcount_table(n):
    idx = np.arange(2**n)
    bits = np.zeros(2**n, dtype=int)
    for k in range(n):
        bits += (idx >> k) & 1
    return bits


class Box:
    """States on R (one qubit, first) and Q (n qubits). Index r*2**n + q."""

    def __init__(self, n, p):
        self.n, self.p, self.D = n, p, 2**n
        pc = popcount_table(n)
        x = np.arange(self.D)
        m = (1-2*p)**pc[x[:, None] ^ x[None, :]]
        self.mult = np.kron(np.ones((2, 2)), m)
        bell = np.zeros(4)
        bell[[0, 3]] = 1/sqrt(2)
        self.bell = np.outer(bell, bell)
        # Bell projector on R and the first box qubit, identity on the rest
        self.target = np.kron(self.bell, np.eye(self.D//2))

    def noise(self, rho):
        return rho*self.mult

    def on_box(self, u, rho):
        w = np.kron(np.eye(2), u)
        return w@rho@w.conj().T

    def encode(self, v):
        """Bell pair on R and A, then the isometry v from A into Q."""
        w = np.kron(np.eye(2), v)
        return w@self.bell@w.conj().T

    def score(self, rho):
        return float(np.real(np.trace(self.target@rho)))

    def negativity(self, rho):
        t = rho.reshape(2, self.D, 2, self.D).transpose(2, 1, 0, 3).reshape(2*self.D, 2*self.D)
        ev = np.linalg.eigvalsh((t + t.conj().T)/2)
        return float(-ev[ev < 0].sum())

    def coherence(self, rho):
        """S(E rho) - S(rho) in nats, E the complete phase wash of Q."""
        x = np.arange(2*self.D) % self.D
        washed = rho*(x[:, None] == x[None, :])
        return entropy(washed) - entropy(rho)

    def run(self, v, us):
        rho = self.encode(v)
        for u in us:
            rho = self.on_box(u, self.noise(rho))
        return rho


def entropy(rho):
    ev = np.linalg.eigvalsh((rho + rho.conj().T)/2)
    ev = ev[ev > 1e-14]
    return float(-(ev*np.log(ev)).sum())


def polar(g):
    u, _, vh = np.linalg.svd(g, full_matrices=False)
    return u@vh


def random_unitary(rng, d):
    z = rng.normal(size=(d, d)) + 1j*rng.normal(size=(d, d))
    q, r = np.linalg.qr(z)
    return q*(np.diag(r)/abs(np.diag(r)))


def seesaw(box, T, rng, v=None, us=None, sweeps=200):
    """Monotone ascent of the final Bell score over an isometric encoder and
    T unitary controls. The score is a positive quadratic form in each factor
    with the others fixed, so replacing a factor by the polar part of its
    gradient cannot lower it. The result is a lower bound on the optimum.
    The last control absorbs a unitary decoder that returns the first qubit."""
    D = box.D
    v = random_unitary(rng, D)[:, :2] if v is None else v
    us = [random_unitary(rng, D) for _ in range(T)] if us is None else list(us)
    last = -1.0
    for _ in range(sweeps):
        # observables pulled back from the end: obs[j] is tested right after control j
        obs = [None]*(T+1)
        obs[T] = box.target
        for j in range(T-1, -1, -1):
            w = np.kron(np.eye(2), us[j])
            obs[j] = box.noise(w.conj().T@obs[j+1]@w)   # tested before noise layer j
        # encoder
        o = obs[0].reshape(2, D, 2, D)
        b = box.bell.reshape(2, 2, 2, 2)
        v = polar(np.einsum('raRc,ck,RkrI->aI', o, v, b))
        rho = box.encode(v)
        for j in range(T):
            sig = box.noise(rho).reshape(2, D, 2, D)
            o = obs[j+1].reshape(2, D, 2, D)
            us[j] = polar(np.einsum('raRc,cd,Rdre->ae', o, us[j], sig))
            rho = box.on_box(us[j], sig.reshape(2*D, 2*D))
        f = box.score(rho)
        if f - last < 1e-12:
            break
        last = f
    return f, v, us


def best_scores(n, p, times, restarts, seed=0):
    """Best final Bell score found for each T, with the bare qubit as a seed."""
    rng = np.random.default_rng(seed)
    box = Box(n, p)
    bare = np.eye(box.D)[:, [0, box.D//2]]     # A stored on the first box qubit
    out = {}
    for T in times:
        best = seesaw(box, T, rng, bare, [np.eye(box.D)]*T)[0]
        for _ in range(restarts):
            best = max(best, seesaw(box, T, rng)[0])
        out[T] = best
    return out


# ---------------------------------------------------- the majority protocol

def hadamards(n):
    h = np.array([[1, 1], [1, -1]])/sqrt(2)
    out = np.eye(1)
    for _ in range(n):
        out = np.kron(out, h)
    return out


def permutation(n, f):
    """Unitary sending the label x to f(x), a bijection on n-bit tuples."""
    u = np.zeros((2**n, 2**n))
    for x in product((0, 1), repeat=n):
        y = f(x)
        u[int(''.join(map(str, y)), 2), int(''.join(map(str, x)), 2)] = 1
    assert np.allclose(u@u.T, np.eye(2**n))
    return u


def majority_run(p, l, t):
    """Brute-force score of t rounds of the length-l block code in a box of
    1 + t(l-1) qubits. Round k decodes block k by majority in the sign basis,
    leaves its l-1 syndrome wires alone from then on, and spreads the decoded
    qubit over l-1 wires that have waited in the all-zero state."""
    n = 1 + t*(l-1)
    box = Box(n, p)

    def block(k):          # wire 0 carries the qubit; round k uses these extra wires
        return [0] + list(range(1 + k*(l-1), 1 + (k+1)*(l-1)))

    def decode(wires):
        def f(x):
            x = list(x)
            m = int(sum(x[w] for w in wires) > l//2)
            first = x[wires[0]]
            for w in wires[1:]:          # keep differences from the first wire
                x[w] ^= first
            x[wires[0]] = m              # reversible: first = m xor [most differences set]
            return tuple(x)
        return permutation(n, f)

    def spread(wires):
        def f(x):
            x = list(x)
            for w in wires[1:]:
                x[w] ^= x[wires[0]]
            return tuple(x)
        return permutation(n, f)

    hall = hadamards(n)

    def sign_basis(perm, fresh=()):
        """perm acts on sign labels. Fresh wires first turn from |0> to |+>."""
        pre = np.eye(1)
        h = np.array([[1, 1], [1, -1]])/sqrt(2)
        for w in range(n):
            pre = np.kron(pre, h if w in fresh else np.eye(2))
        return hall@perm@hall@pre

    v = (sign_basis(spread(block(0)), block(0)[1:]))[:, [0, 2**(n-1)]]
    us = []
    for k in range(t):
        u = sign_basis(decode(block(k)))
        if k+1 < t:
            u = sign_basis(spread(block(k+1)), block(k+1)[1:])@u
        us.append(u)
    rho = box.run(v, us)
    assert abs(np.trace(rho) - 1) < TOL
    return n, box.score(rho)


# ------------------------------------------------------- the two criteria

def damped_pair(gamma):
    """Bell pair with amplitude damping of strength gamma on the box half."""
    k0 = np.array([[1, 0], [0, sqrt(1-gamma)]])
    k1 = np.array([[0, sqrt(gamma)], [0, 0]])
    bell = np.zeros(4)
    bell[[0, 3]] = 1/sqrt(2)
    b = np.outer(bell, bell)
    return sum(np.kron(np.eye(2), k)@b@np.kron(np.eye(2), k).T for k in (k0, k1))


def criteria():
    """Three finite facts used in the scope comparison."""
    facts = {}
    # (a) Hilbert-Schmidt distance to a product state for a perfect stored pair
    #     padded with n-1 uniform qubits: sqrt(3/4) 2^(-(n-1)/2).
    bell = Box(1, 0.1).bell
    for n in (1, 5, 9):
        pad = np.eye(2**(n-1))/2**(n-1)
        gap = np.linalg.norm(np.kron(bell, pad) - np.kron(np.eye(4)/4, pad))
        assert abs(gap - sqrt(3/4)*2**(-(n-1)/2)) < TOL
        facts[f"hs_gap_n{n}"] = gap
    # (b) Bell overlap of rho is at most 1/2 plus its Hilbert-Schmidt distance
    #     from any separable state: the projector has Hilbert-Schmidt norm one.
    rng = np.random.default_rng(5)
    for _ in range(200):
        z = rng.normal(size=(4, 4)) + 1j*rng.normal(size=(4, 4))
        rho = z@z.conj().T
        rho /= np.trace(rho).real
        a = rng.normal(size=2) + 1j*rng.normal(size=2)
        c = rng.normal(size=2) + 1j*rng.normal(size=2)
        prod = np.kron(np.outer(a, a.conj()), np.outer(c, c.conj()))
        prod /= np.trace(prod).real
        assert np.trace(bell@prod).real <= 0.5 + TOL
        assert np.trace(bell@rho).real <= 0.5 + np.linalg.norm(rho - prod) + TOL
    # (c) An entangled pair on which no channel applied to the box half passes
    #     the Bell test above one half. If rho <= 1 (x) sigma with tr sigma = 1
    #     then every such channel L gives <bell| (id (x) L) rho |bell> <= 1/2.
    gamma = 0.85
    rho = damped_pair(gamma)
    u = gamma/4
    sigma = np.diag([0.5 + u, 0.5 - u])
    slack = np.linalg.eigvalsh(np.kron(np.eye(2), sigma) - rho).min()
    assert slack >= -TOL
    neg = Box(1, 0.1).negativity(rho)
    assert abs(neg - 0.075) < TOL and np.trace(bell@rho).real < 0.5
    # Partial transpose keeps the Hilbert-Schmidt norm and a separable state
    # has transposed trace norm one, so on two qubits every separable state is
    # at Hilbert-Schmidt distance at least the negativity.
    for _ in range(200):
        a = rng.normal(size=2) + 1j*rng.normal(size=2)
        c = rng.normal(size=2) + 1j*rng.normal(size=2)
        prod = np.kron(np.outer(a, a.conj()), np.outer(c, c.conj()))
        assert np.linalg.norm(rho - prod/np.trace(prod).real) >= neg - TOL
    facts["damped_negativity"] = neg
    # (d) In the other direction on two qubits: a pair with negativity m becomes
    #     positive under partial transpose after mixing in the uniform state
    #     with weight 4m/(1+4m), which moves it by at most 8m in trace norm.
    #     For two qubits a positive partial transpose means separable
    #     (Peres and Horodecki; a standard fact, not re-read for this note).
    one = Box(1, 0.1)
    worst = 0.0
    for _ in range(300):
        z = rng.normal(size=(4, 2)) + 1j*rng.normal(size=(4, 2))
        tau = z@z.conj().T
        tau /= np.trace(tau).real
        m = one.negativity(tau)
        w = 4*m/(1 + 4*m)
        mixed = (1-w)*tau + w*np.eye(4)/4
        assert one.negativity(mixed) < TOL
        moved = np.abs(np.linalg.eigvalsh(tau - mixed)).sum()
        assert moved <= 8*m + TOL
        worst = max(worst, moved/m if m > 1e-6 else 0.0)
    facts["two_qubit_trace_distance_over_negativity"] = worst
    facts["damped_certificate_slack"] = float(slack)
    facts["damped_score"] = float(np.trace(bell@rho).real)
    return facts


# -------------------------------------------------- one layer, any state

def layer_drop(n, p, samples, seed=1):
    """Negativity before and after one noise layer on random entangled states.
    Joined.payment needs a strictly positive drop whenever the negativity is
    positive. Returns the least observed ratio drop/negativity."""
    rng = np.random.default_rng(seed)
    box = Box(n, p)
    least = 1.0
    for k in range(samples):
        rank = 1 + k % 3
        z = rng.normal(size=(2*box.D, rank)) + 1j*rng.normal(size=(2*box.D, rank))
        rho = z@z.conj().T
        rho /= np.trace(rho).real
        m = box.negativity(rho)
        if m < 1e-3:
            continue
        drop = m - box.negativity(box.noise(rho))
        assert drop > 0
        least = min(least, drop/m)
    return least


def code_drop(p, l):
    """The length-l sign repetition code: coherence in nats and the exact
    one-layer drop of negativity, which equals the majority failure chance."""
    box = Box(l, p)
    plus = np.ones(2**l)/sqrt(2**l)
    minus = np.array([(-1)**bin(x).count('1') for x in range(2**l)])/sqrt(2**l)
    v = np.stack([(plus+minus)/sqrt(2), (plus-minus)/sqrt(2)], axis=1)
    rho = box.encode(v)
    drop = box.negativity(rho) - box.negativity(box.noise(rho))
    return box.coherence(rho), drop


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--full", action="store_true", help="larger boxes and more restarts")
    args = parser.parse_args()

    print("Constants of the n/ln n statement (natural logarithms)")
    for p, d in ((0.1, 0.4), (0.1, 0.25), (0.25, 0.25), (0.01, 0.4)):
        k = lean_constants(p, d)
        print(f"  p={p} delta={d}: c={k['c']:.4f} C={k['C']:.4g} C/c={k['C']/k['c']:.3g} "
              f"ceiling proved from n=2^{k['log2_n_ceiling_starts']:.4g}, "
              f"below the linear ceiling from ln n={k['ln_n_beats_linear']:.4g}")

    print("Explicit ceilings at p=0.1, score 0.9")
    for n in (10, 100, 1000):
        print(f"  n={n}: linear {linear_ceiling(n, 0.1, 0.9):.1f}, "
              f"cubic of Theorem 5.2 at eps=0.4: {cubic_time(n, 0.1, 0.4):.4g}")

    print("Block majority construction, exact score against guarantee and linear ceiling")
    cases = [(3, 1), (3, 2), (3, 3), (5, 1)] + ([(3, 4), (5, 2)] if args.full else [])
    for p in (0.05, 0.1, 0.2):
        for l, t in cases:
            n, f = majority_run(p, l, t)
            q = majority_failure(p, l)
            closed = (1 + (1-2*q)**t)/2
            assert abs(f - closed) < 1e-9 and f >= 1 - t*q - TOL
            assert f <= 0.5 or t <= linear_ceiling(n, p, f) + TOL
            print(f"  p={p} l={l} t={t} n={n}: score {f:.6f}, guarantee {1-t*q:.6f}, "
                  f"ceiling at that score {linear_ceiling(n, p, f) if f > 0.5 else float('inf'):.2f}")

    print("Best score found by monotone ascent over unitary controls")
    sizes = (1, 2, 3, 4) if args.full else (1, 2, 3)
    restarts = 12 if args.full else 4
    for p in (0.1, 0.25):
        for n in sizes:
            found = best_scores(n, p, range(1, 9 if args.full else 7), restarts)
            for T, f in found.items():
                assert f <= 0.5 + TOL or T <= linear_ceiling(n, p, f) + TOL
            row = " ".join(f"{T}:{f:.4f}" for T, f in found.items())
            life = {d: max([T for T, f in found.items() if f >= 0.5+d-TOL], default=0) for d in (0.25, 0.4)}
            print(f"  p={p} n={n}: {row} | last T with score>=0.75: {life[0.25]}"
                  f" (ceiling {linear_ceiling(n, p, 0.75):.1f}), >=0.9: {life[0.4]}"
                  f" (ceiling {linear_ceiling(n, p, 0.9):.1f})")

    print("One noise layer")
    for n in (1, 2, 3):
        print(f"  n={n}: least drop/negativity over random states {layer_drop(n, 0.1, 300):.4f}")
    for l in (1, 3, 5, 7):
        coh, drop = code_drop(0.1, l)
        assert abs(drop - majority_failure(0.1, l)) < 1e-9
        print(f"  sign code l={l}: coherence {coh:.4f} nats, drop {drop:.3e}, "
              f"-ln(drop)/coherence {-log(drop)/coh:.3f}")

    print("Criteria")
    for name, value in criteria().items():
        print(f"  {name}: {value:.6f}")


if __name__ == "__main__":
    main()
