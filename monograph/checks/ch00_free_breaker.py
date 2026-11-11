"""Checks of the breaker's claims, ch00_free_breaker_runs.v, ch00_free_breaker_odds.v,
ch00_free_breaker_shannon.v and ch00_free_breaker_quantum.v, on small cases.

Written apart from the proofs.  Every never-forgetting whole on the point beside an
outside of 1, 2 or 3 states is walked; every set of possible states and every
reshuffle on small outsides is tried; odds that lose nothing on average, the Renyi
measures and the whole-number Shannon forms are tried on random cases drawn with a
fixed seed; the endless worlds are run for a long stretch.  Exact arithmetic
(fractions) wherever the claim is exact; Shannon uncertainty in floating point with a
stated tolerance.  The quantum example is checked in floating point and against the
integer matrix of ch00_free_breaker_quantum.v.  Prints a line per check and the number
of failures."""
from fractions import Fraction as F
from itertools import permutations, product, combinations
import math, random

random.seed(20261107)
O, I, N = 0, 1, 2          # open, shut as the point, shut as not the point
fails = []
report = []

def states(k):
    return [(s, e) for s in (O, I, N) for e in range(k)]

# ---------------------------------------------------------------------------
# 1. Every never-forgetting whole on (point, outside of k states), k = 1..3:
#    walk every permutation, every run from an open state.
# ---------------------------------------------------------------------------
for k in (1, 2, 3):
    W = states(k)
    idx = {w: i for i, w in enumerate(W)}
    max_same = max_any = 0
    rule_shuts = 0
    forever = 0
    for perm in permutations(range(len(W))):
        G = lambda w: W[perm[idx[w]]]
        # rule everywhere and some open shuts
        if all(G((s, e))[0] == s for s in (I, N) for e in range(k)):
            if any(G((O, e))[0] != O for e in range(k)):
                rule_shuts += 1
        for e0 in range(k):
            x0 = (O, e0); x = x0; seq = [x0]
            for _ in range(3 * k + 1):
                x = G(x); seq.append(x)
                if x == x0: break
            if x != x0:
                forever += 1; continue
            L = len(seq) - 1
            for t in range(L):
                if seq[t][0] == O and seq[t + 1][0] != O:
                    c = seq[t + 1][0]
                    same = 0; outs = []
                    u = t + 1
                    while seq[u % L][0] == c and same <= L:
                        outs.append(seq[u % L][1]); same += 1; u += 1
                    if len(set(outs)) != len(outs): fails.append(('repeat outside', k, perm))
                    anyc = 0; u = t + 1
                    while seq[u % L][0] != O and anyc <= L:
                        anyc += 1; u += 1
                    max_same = max(max_same, same); max_any = max(max_any, anyc)
    if forever: fails.append(('shut forever in a finite world', k))
    if rule_shuts: fails.append(('rule everywhere and a shutting', k))
    if max_same != k: fails.append(('same-way stretch bound not met exactly', k, max_same))
    if max_any != 2 * k: fails.append(('any-way stretch', k, max_any))
    report.append(f"wholes k={k}: max shut stretch same way={max_same} (bound {k}), "
                  f"any way={max_any} (bound {2*k}), runs shut forever={forever}, "
                  f"rule-everywhere worlds with a shutting={rule_shuts}")

# ---------------------------------------------------------------------------
# 2. Possibilities: |points after| * |outsides after| >= |states before|;
#    and the only ways the point narrows with the outside not widening start
#    from a correlated (non-product) set.
# ---------------------------------------------------------------------------
for k in (1, 2):
    W = states(k)
    loophole = loophole_product = 0
    for perm in permutations(range(len(W))):
        G = {W[i]: W[perm[i]] for i in range(len(W))}
        for r in range(1, len(W) + 1):
            for S in combinations(W, r):
                P2 = {G[x][0] for x in S}; E2 = {G[x][1] for x in S}
                P1 = {x[0] for x in S}; E1 = {x[1] for x in S}
                if len(P2) * len(E2) < len(S): fails.append(('count', k, perm, S))
                if len(P2) < len(P1) and len(E2) <= len(E1):
                    loophole += 1
                    if len(S) == len(P1) * len(E1): loophole_product += 1
    if loophole_product: fails.append(('product loophole', k))
    report.append(f"possibilities k={k}: narrowing with no new outside: {loophole} cases, "
                  f"from a product start: {loophole_product}")

# ---------------------------------------------------------------------------
# 3. Odds.
# ---------------------------------------------------------------------------
def H(p):
    return -sum(float(x) * math.log2(float(x)) for x in p if x > 0)

def marg(dist, k):
    P = [sum(dist[(s, e)] for e in range(k)) for s in (O, I, N)]
    E = [sum(dist[(s, e)] for s in (O, I, N)) for e in range(k)]
    return P, E

def rand_prob(n, den=12, allow_zero=True):
    while True:
        w = [random.randint(0 if allow_zero else 1, den) for _ in range(n)]
        if sum(w) > 0:
            t = sum(w); return [F(x, t) for x in w]

def rand_ds(n, m=4):
    """A random doubly stochastic matrix as a mixture of m permutations."""
    ws = rand_prob(m, allow_zero=False)
    M = [[F(0)] * n for _ in range(n)]
    for w in ws:
        p = list(range(n)); random.shuffle(p)
        for kcol in range(n): M[p[kcol]][kcol] += w
    return M

def majorized(a, b):
    """True when a is majorized by b (a is at least as spread as b)."""
    a = sorted(a, reverse=True); b = sorted(b, reverse=True)
    sa = sb = F(0)
    for x, y in zip(a, b):
        sa += x; sb += y
        if sa > sb: return False
    return sa == sb

TOL = 1e-9
ds_trials = 0
for k in (1, 2, 3):
    W = states(k); n = len(W)
    for trial in range(3000):
        M = rand_ds(n)
        # rows and columns sum to one
        for j in range(n):
            if sum(M[j]) != 1 or sum(M[i][j] for i in range(n)) != 1: fails.append(('ds', k))
        p = rand_prob(3); q = rand_prob(k)
        before = {(s, e): p[s] * q[e] for (s, e) in W}
        after = {W[j]: sum(M[j][i] * before[W[i]] for i in range(n)) for j in range(n)}
        sb = {w for w in W if before[w] > 0}; sa = {w for w in W if after[w] > 0}
        if len(sa) < len(sb): fails.append(('support narrowed', k))
        if not majorized(list(after.values()), list(before.values())): fails.append(('majorization', k))
        P1, E1 = marg(before, k); P2, E2 = marg(after, k)
        if H(P2) + H(E2) < H(P1) + H(E1) - TOL: fails.append(('shannon', k, p, q))
        if H(P2) < H(P1) - TOL and H(E2) <= H(E1) + TOL: fails.append(('shannon break', k))
        if max(P2) == 1:
            if H(E2) < H(P1) + H(E1) - TOL: fails.append(('shut for sure, outside too small', k))
        ds_trials += 1
report.append(f"odds, nothing lost on average: {ds_trials} random steps from starts where the "
              f"outside does not know the road; support never narrowed, whole always more spread, "
              f"point's Shannon drop never exceeded the outside's rise")

# 3b. Exhaustive over every permutation, product starts: Shannon holds,
#     guessing chance can break.
def guess(p): return max(p)
def collide(p): return sum(x * x for x in p)
shannon_viol = guess_breaks = coll_breaks = 0
examples = {}
for k in (2, 3):
    W = states(k); n = len(W)
    starts = [([F(1, 2), F(1, 2), F(0)], [F(1, 2), F(1, 4), F(1, 4)][:k] if k == 3 else [F(1, 2), F(1, 2)]),
              ([F(1, 3), F(1, 3), F(1, 3)], [F(1, 2), F(1, 3), F(1, 6)][:k] if k == 3 else [F(2, 3), F(1, 3)]),
              ([F(1, 2), F(1, 4), F(1, 4)], [F(3, 5), F(1, 5), F(1, 5)][:k] if k == 3 else [F(3, 4), F(1, 4)])]
    for p, q in starts:
        before = [p[s] * q[e] for (s, e) in W]
        P1, E1 = marg(dict(zip(W, before)), k)
        for perm in permutations(range(n)):
            after = [F(0)] * n
            for i in range(n): after[perm[i]] = before[i]
            P2, E2 = marg(dict(zip(W, after)), k)
            if H(P2) + H(E2) < H(P1) + H(E1) - TOL: shannon_viol += 1
            if guess(P2) > guess(P1) and guess(E2) >= guess(E1):
                guess_breaks += 1; examples.setdefault(('guess', k), (p, q, perm, P2, E2))
            if collide(P2) > collide(P1) and collide(E2) >= collide(E1):
                coll_breaks += 1; examples.setdefault(('collide', k), (p, q, perm, P2, E2))
if shannon_viol: fails.append(('shannon exhaustive', shannon_viol))
if guess_breaks == 0: fails.append('expected a guessing-chance break')
report.append(f"every reshuffle, k=2,3, three product starts each: Shannon sum never fell "
              f"({shannon_viol} violations); point easier to guess and outside no harder: "
              f"{guess_breaks} reshuffles; same for the collision measure: {coll_breaks}")
for key, val in examples.items():
    p, q, perm, P2, E2 = val
    report.append(f"  first {key[0]} break, k={key[1]}: point {[str(x) for x in p]} outside "
                  f"{[str(x) for x in q]} -> point {[str(x) for x in P2]} outside {[str(x) for x in E2]}")

# 3c. The Coq guessing example, re-run.
W3 = states(3)
step = {w: w for w in W3}
step.update({(O,0):(I,1),(O,1):(O,0),(I,1):(N,0),(N,0):(O,1)})
if sorted(step.values()) != sorted(W3): fails.append('guess step not a reshuffle')
pw = {O: F(1,2), I: F(1,2), N: F(0)}; qw = [F(1,2), F(1,4), F(1,4)]
before = {w: pw[w[0]] * qw[w[1]] for w in W3}
after = {step[w]: before[w] for w in W3}
P1, E1 = marg(before, 3); P2, E2 = marg(after, 3)
if [x * 8 for x in P2] != [2, 5, 1] or [x * 8 for x in E2] != [4, 2, 2]: fails.append('guess numbers')
report.append(f"guessing example: point Shannon {H(P1):.4f} -> {H(P2):.4f}, outside Shannon "
              f"{H(E1):.4f} -> {H(E2):.4f}; chance shut as the point {P1[1]} -> {P2[1]}, outside odds "
              f"{[str(x) for x in E1]} -> {[str(x) for x in E2]}")

# 3d. A correlated start: the point's Shannon falls, the outside's does not rise.
before = {(O, 0): F(1, 2), (I, 1): F(1, 2)}
swap0 = lambda w: {(O, 0): (I, 0), (I, 0): (O, 0)}.get(w, w)
after = {swap0(w): v for w, v in before.items()}
Pb = [sum(v for w, v in before.items() if w[0] == s) for s in (O, I, N)]
Pa = [sum(v for w, v in after.items() if w[0] == s) for s in (O, I, N)]
Eb = [sum(v for w, v in before.items() if w[1] == e) for e in (0, 1)]
Ea = [sum(v for w, v in after.items() if w[1] == e) for e in (0, 1)]
if not (H(Pa) == 0 and H(Pb) == 1 and Ea == Eb): fails.append('correlated example')
report.append(f"correlated start: point {H(Pb)} -> {H(Pa)} bits, outside odds {Eb} -> {Ea} (unchanged)")

# 3e. Both parts easier to guess; both parts more concentrated by collision.
W2 = [(s, e) for s in (O, I, N) for e in (0, 1)]
bstep = {w: w for w in W2}
bstep.update({(N, 0): (O, 1), (O, 1): (I, 0), (I, 0): (N, 0)})
b_before = {(s, e): [5, 5, 0][s] * [4, 6][e] for (s, e) in W2}       # out of 100
b_after = {bstep[w]: v for w, v in b_before.items()}
P1, E1 = marg({w: F(v, 100) for w, v in b_before.items()}, 2)
P2, E2 = marg({w: F(v, 100) for w, v in b_after.items()}, 2)
if not (max(P2) > max(P1) and max(E2) > max(E1)): fails.append('both easier')
if not (H(P2) + H(E2) > H(P1) + H(E1)): fails.append('both easier: Shannon should rise')
report.append(f"both easier to guess: point best {max(P1)} -> {max(P2)}, outside best {max(E1)} -> "
              f"{max(E2)}; Shannon sum {H(P1)+H(E1):.4f} -> {H(P2)+H(E2):.4f}")
cstep = {w: w for w in W3}
cstep.update({(N, 2): (O, 0), (O, 0): (N, 2), (O, 2): (I, 1), (I, 1): (O, 2)})
c_before = {(s, e): [1, 2, 0][s] * [1, 1, 3][e] for (s, e) in W3}     # out of 15
c_after = {cstep[w]: v for w, v in c_before.items()}
P1, E1 = marg({w: F(v, 15) for w, v in c_before.items()}, 3)
P2, E2 = marg({w: F(v, 15) for w, v in c_after.items()}, 3)
if not (collide(P2) > collide(P1) and collide(E2) > collide(E1)): fails.append('collision both')
if not (H(P2) + H(E2) > H(P1) + H(E1)): fails.append('collision: Shannon should rise')
report.append(f"both more concentrated by collision: point {collide(P1)} -> {collide(P2)}, outside "
              f"{collide(E1)} -> {collide(E2)}; Shannon sum {H(P1)+H(E1):.4f} -> {H(P2)+H(E2):.4f}")

# 3f. Renyi measures, random scan from starts where the outside does not know.
def renyi(p, a):
    if a == 1: return H(p)
    if a == 'inf': return -math.log2(float(max(p)))
    if a == 0: return math.log2(sum(1 for x in p if x > 0))
    return math.log2(sum(float(x) ** a for x in p if x > 0)) / (1 - a)
scan = {a: 0 for a in (0, 0.5, 1, 2, 3, 'inf')}
for trial in range(40000):
    k = random.choice([2, 3, 4]); Wk = states(k)
    p = rand_prob(3, 10); q = rand_prob(k, 10)
    before = [p[s] * q[e] for (s, e) in Wk]
    perm = list(range(len(Wk))); random.shuffle(perm)
    after = [F(0)] * len(Wk)
    for i in range(len(Wk)): after[perm[i]] = before[i]
    P2 = [sum(after[s * k + e] for e in range(k)) for s in range(3)]
    E2 = [sum(after[s * k + e] for s in range(3)) for e in range(k)]
    for a in scan:
        if renyi(P2, a) < renyi(p, a) - 1e-9 and renyi(E2, a) <= renyi(q, a) + 1e-9: scan[a] += 1
if scan[0] or scan[1]: fails.append(('renyi 0 or 1 broke', scan))
report.append(f"Renyi scan, 40000 random reshuffles from unknowing starts, point fell and outside "
              f"did not rise: {scan}")

# 3g. The whole-number Shannon statement of ch00_free_breaker_shannon.v, big integers.
def Zw(ws):
    r = 1
    for w in ws: r *= w ** w
    return r
zfails = 0
for trial in range(4000):
    k = random.choice([1, 2, 3, 4]); Wk = states(k)
    a = [random.randint(0, 5) for _ in range(3)]; b = [random.randint(0, 5) for _ in range(k)]
    n = [a[s] * b[e] for (s, e) in Wk]
    perm = list(range(len(Wk))); random.shuffle(perm)
    m = [0] * len(Wk)
    for i in range(len(Wk)): m[perm[i]] = n[i]
    Pn = [sum(n[s * k + e] for e in range(k)) for s in range(3)]; En = [sum(n[s * k + e] for s in range(3)) for e in range(k)]
    Pm = [sum(m[s * k + e] for e in range(k)) for s in range(3)]; Em = [sum(m[s * k + e] for s in range(3)) for e in range(k)]
    D = sum(n)
    if Zw(Pm) * Zw(Em) > Zw(Pn) * Zw(En): zfails += 1
    if Zw(Pn) * Zw(En) > D ** D * Zw(n): zfails += 1
    if Zw(Pm) * Zw(Em) > D ** D * Zw(m): zfails += 1
if zfails: fails.append(('Z form', zfails))
report.append(f"whole-number Shannon form: 4000 random unknowing starts and reshuffles, {zfails} failures")

# 3h. The whole-number Shannon form with odds that lose nothing on average.
dsz = 0
for trial in range(1500):
    k = random.choice([1, 2, 3]); Wk = states(k); nW = len(Wk)
    Nn = random.randint(1, 3)
    Mx = [[0] * nW for _ in range(nW)]
    for _ in range(Nn):
        pp = list(range(nW)); random.shuffle(pp)
        for x in range(nW): Mx[pp[x]][x] += 1
    a = [random.randint(0, 4) for _ in range(3)]; b = [random.randint(0, 4) for _ in range(k)]
    n = [a[s] * b[e] for (s, e) in Wk]
    m = [sum(Mx[y][x] * n[x] for x in range(nW)) for y in range(nW)]
    D = sum(n)
    Pn = [sum(n[s * k + e] for e in range(k)) for s in range(3)]; En = [sum(n[s * k + e] for s in range(3)) for e in range(k)]
    Pm = [sum(m[s * k + e] for e in range(k)) for s in range(3)]; Em = [sum(m[s * k + e] for s in range(3)) for e in range(k)]
    if Zw(m) > Nn ** (Nn * D) * Zw(n) ** Nn: dsz += 1
    if Zw(Pm) * Zw(Em) > Nn ** (2 * Nn * D) * (Zw(Pn) * Zw(En)) ** Nn: dsz += 1
if dsz: fails.append(('DS Z form', dsz))
report.append(f"whole-number Shannon form with odds: 1500 random doubly stochastic steps, {dsz} failures")

# ---------------------------------------------------------------------------
# 4. The Coq worlds, re-run for a stretch.
# ---------------------------------------------------------------------------
def clockswap(w):
    s, n = w
    if n == 0: s = {O: I, I: O, N: N}[s]
    return (s, n + 1)
x = (O, 0)
for t in range(1, 200):
    x = clockswap(x)
    if x != (I, t): fails.append(('clockswap', t))
seen = {}
for s in (O, I, N):
    for n in range(300):
        y = clockswap((s, n))
        if y in seen: fails.append(('clockswap forgets', s, n))
        seen[y] = (s, n)

def conv(w):
    s, z = w
    if s == O: return (O, z + 1) if z < 0 else ((I, 0) if z == 0 else (O, z))
    if s == I: return (I, z + 1) if z >= 0 else (I, z)
    return (N, z)
img = {}
for s in (O, I, N):
    for z in range(-300, 301):
        y = conv((s, z))
        if y in img: fails.append(('conv forgets', s, z))
        img[y] = (s, z)
for s in (O, I, N):
    for z in range(-250, 251):
        if (s, z) not in img: fails.append(('conv: no past', s, z))
x = (O, 0); outs = set()
for t in range(1, 300):
    x = conv(x)
    if x[0] != I: fails.append(('conv reopened', t))
    if x[1] in outs: fails.append(('conv outside repeated', t))
    outs.add(x[1])

def slide(w):
    s, n = w
    if s == O: return (I, 0) if n == 0 else (O, n - 1)
    return (s, n)
if slide((O, 0)) != slide((I, 0)): fails.append('slide should merge')

def overwrite(w):
    s, b = w
    return (I, True) if s == O else ((I, False) if s == I else (N, b))
for a, b in product([(s, v) for s in (O, I, N) for v in (False, True)], repeat=2):
    if overwrite(a) == overwrite(b) and a[0] != b[0]: fails.append('overwrite lost the road')

def cyc(n, w):
    s, e = w
    if s == O: return (I, 0) if e == 0 else (O, e)
    if s == I:
        if e + 1 < n: return (I, e + 1)
        if e + 1 == n: return (O, 0)
        return (I, e)
    return (N, e)
for n in range(1, 30):
    imgs = {}
    for s in (O, I, N):
        for e in range(n + 5):
            y = cyc(n, (s, e))
            if y in imgs: fails.append(('cyc forgets', n))
            imgs[y] = 1
    x = (O, 0); stretch = 0
    while True:
        x = cyc(n, x)
        if x[0] == I: stretch += 1
        else: break
    if stretch != n or x != (O, 0): fails.append(('cyc stretch', n, stretch))
report.append("Coq worlds re-run: clock swap, integer belt, slide, overwrite, cycle through n")

# ---------------------------------------------------------------------------
# 5. The quantum example in floating point.
# ---------------------------------------------------------------------------
# Plain Python, 4 by 4.  Basis order: (open,0), (open,1), (shut,0), (shut,1).
def matmul(A, B):
    return [[sum(A[i][t] * B[t][j] for t in range(len(B))) for j in range(len(B[0]))]
            for i in range(len(A))]
def matvec(A, v):
    return [sum(A[i][t] * v[t] for t in range(len(v))) for i in range(len(A))]
def transpose(A):
    return [list(col) for col in zip(*A)]
def close_to(A, B, tol=1e-12):
    return all(abs(a - b) <= tol for ra, rb in zip(A, B) for a, b in zip(ra, rb))
r = 1 / math.sqrt(2)
CNOT = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]]
R = [[r, -r], [r, r]]
I2 = [[1, 0], [0, 1]]
RI = [[R[a][b] * I2[c][d] for b in range(2) for d in range(2)] for a in range(2) for c in range(2)]
U = matmul(RI, CNOT)
I4 = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
psi = [r, 0, 0, r]
out = matvec(U, psi)
def parts(v):
    m = [[v[0], v[1]], [v[2], v[3]]]          # rows: point, columns: outside
    return matmul(m, transpose(m)), matmul(transpose(m), m)
def eig2(rho):
    """Eigenvalues of a symmetric 2 by 2 matrix."""
    a, b, d = rho[0][0], rho[0][1], rho[1][1]
    mid, rad = (a + d) / 2, math.sqrt(((a - d) / 2) ** 2 + b * b)
    return [mid - rad, mid + rad]
def vn(rho):
    return -sum(x * math.log2(x) for x in eig2(rho) if x > 1e-12)
rp, re_ = parts(psi); rp2, re2 = parts(out)
if not close_to(matmul(transpose(U), U), I4): fails.append('U not a rotation')
if not close_to([out], [[0, 0, 1, 0]]): fails.append('U does not shut')
# The Coq file's W is U times sqrt 2, entry by entry: W (p, e) (p', e') is row (p, e),
# column (p', e').
W_coq = [[1, 0, 0, -1], [0, 1, -1, 0], [1, 0, 0, 1], [0, 1, 1, 0]]
if not close_to([[u * math.sqrt(2) for u in row] for row in U], W_coq): fails.append('U is not W / sqrt 2')
if not (abs(vn(rp) - 1) < 1e-9 and abs(vn(re_) - 1) < 1e-9 and vn(rp2) < 1e-9 and vn(re2) < 1e-9):
    fails.append('quantum parts')
report.append(f"quantum: point {vn(rp):.3f} -> {vn(rp2):.3f} bits, outside {vn(re_):.3f} -> "
              f"{vn(re2):.3f} bits, whole stays a single definite state")

for line in report: print(line)
print('failures:', len(fails))
for f in fails[:20]: print(f)
