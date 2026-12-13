"""Straight-line register programs for Tree Evaluation on complete binary trees, with exact
counts of registers, operations and irreversible operations, and a vectorised verifier.

Tree: height h, heap numbering 1..N (root 1, children 2v, 2v+1), leaves 2^h..2^(h+1)-1.
Instance: one bit per leaf; each internal node u has a table f_u:{0,1}^2->{0,1}, f_u(x,y)=T_u[2x+y].
ANF (= multilinear extension in characteristic 2): f = a + b x + c y + d x y.

Instruction set (each counts as ONE operation):
  ('add', t, fn, reads)   R[t] <- R[t] + fn(R[reads], inputs)   t not in reads  -> bijective (reversible)
  ('scale', t, alpha)     R[t] <- alpha * R[t], alpha != 0                       -> bijective (reversible)
  ('wipe', t)             R[t] <- 0                                              -> irreversible, erases one register
For pebbling, 'add' over GF(2) is r ^= x_leaf or r ^= f_u(r_l, r_r) (one pebble move).
"""
import numpy as np

# ---------------- GF(4) = GF(2)[w]/(w^2+w+1), elements 0,1,2=w,3=w+1 ----------------
GF4_MUL = np.array([[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]], dtype=np.int8)
GF4_INV = {1: 1, 2: 3, 3: 2}
W = 2  # primitive cube root of unity, order m = 3


def g4mul(a, b):
    return GF4_MUL[a, b]


def g4pow(x, e):
    r = 1
    for _ in range(e % 3):
        r = int(GF4_MUL[r, x])
    return r


# ---------------- instances ----------------
class Tree:
    def __init__(self, h):
        self.h = h
        self.N = 2 ** (h + 1) - 1
        self.first_leaf = 2 ** h

    def is_leaf(self, v):
        return v >= self.first_leaf

    def internal(self):
        return range(1, self.first_leaf)


def anf(T):
    """T: (...,4) bits -> a,b,c,d arrays"""
    a = T[..., 0]
    b = T[..., 0] ^ T[..., 2]
    c = T[..., 0] ^ T[..., 1]
    d = T[..., 0] ^ T[..., 1] ^ T[..., 2] ^ T[..., 3]
    return a, b, c, d


def true_values(tree, leaves, tables):
    """leaves: (B, 2^h) bits indexed by v-first_leaf; tables: (B, N+1, 4). returns val (B, N+1)."""
    Bn = leaves.shape[0]
    val = np.zeros((Bn, tree.N + 1), dtype=np.int8)
    val[:, tree.first_leaf:] = leaves
    for v in range(tree.first_leaf - 1, 0, -1):
        idx = 2 * val[:, 2 * v] + val[:, 2 * v + 1]
        val[:, v] = tables[np.arange(Bn), v, idx]
    return val


# ---------------- programs ----------------
class Program:
    def __init__(self, nregs, field, name):
        self.nregs = nregs
        self.field = field  # 2 or 4
        self.instrs = []
        self.name = name

    def emit(self, ins):
        if ins[0] == 'add':
            assert ins[1] not in ins[3], "target read by its own update"
        if ins[0] == 'scale':
            assert ins[2] != 0
        self.instrs.append(ins)

    def counts(self):
        c = {'ops': len(self.instrs), 'reversible': 0, 'irreversible': 0}
        for ins in self.instrs:
            if ins[0] == 'wipe':
                c['irreversible'] += 1
            else:
                c['reversible'] += 1
        c['reg_bits'] = self.nregs * (1 if self.field == 2 else 2)
        c['erased_bits'] = c['irreversible'] * (1 if self.field == 2 else 2)
        c['pc_bits'] = int(np.ceil(np.log2(len(self.instrs) + 1)))
        return c

    def run(self, R, leaves, tables, coef):
        """R: (nregs, B) int8 register file (modified in place)."""
        add = (lambda x, y: x ^ y)  # char 2 for both fields
        for ins in self.instrs:
            if ins[0] == 'add':
                _, t, fn, reads = ins
                R[t] = add(R[t], fn(R, leaves, tables, coef))
            elif ins[0] == 'scale':
                R[ins[1]] = GF4_MUL[ins[2], R[ins[1]]]
            elif ins[0] == 'wipe':
                R[ins[1]] = 0
        return R


# ----- instruction factories (closures over node/leaf indices) -----
def leaf_add(tree, v, c=1, field=2):
    j = v - tree.first_leaf
    if field == 2:
        return lambda R, L, T, K: L[:, j]
    return lambda R, L, T, K: GF4_MUL[c, L[:, j]]


def cm_poly(u, l, r, alpha, c):
    """c * p_u(alpha*R_l, alpha*R_r) over GF(4), p_u = a + bX + cY + dXY."""
    def fn(R, L, T, K):
        a, b, cc, d = K[u]
        X = GF4_MUL[alpha, R[l]]
        Y = GF4_MUL[alpha, R[r]]
        val = a ^ GF4_MUL[b, X] ^ GF4_MUL[cc, Y] ^ GF4_MUL[d, GF4_MUL[X, Y]]
        return GF4_MUL[c, val]
    return fn


def boc_q(u, l, r, k):
    """BOC stage polynomial over GF(2): q0 = d*l*r + b*l + a, q1 = d*l*r + b*l + c*r,
    q2 = d*l*r + c*r, q3 = d*l*r."""
    def fn(R, L, T, K):
        a, b, cc, d = K[u]
        x, y = R[l], R[r]
        v = d & x & y
        if k in (0, 1):
            v = v ^ (b & x)
        if k in (1, 2):
            v = v ^ (cc & y)
        if k == 0:
            v = v ^ a
        return v
    return fn


def peb_node(u, l, r):
    def fn(R, L, T, K):
        idx = 2 * R[l] + R[r]
        return T[np.arange(T.shape[0]), u, idx]
    return fn


# ----- Cook-Mertz (variant without scaling instructions; Lemma 12 identity) -----
def gen_cm(tree, variant='scaled_add'):
    """3 registers over GF(4). Node u, output register o, coefficient c: adds c*f_u into R[o].
    variant 'scaled_add': child asked to add (w^-i - w^-(i-1)) * g, then R[o] += c*p(w^i R_l, w^i R_r);
       after i = m the child registers are back to their initial content (gamma_m = 0).
    variant 'lemma14': Cook-Mertz Lemma 14 literally (scale by (w^-1 - 1)^-1, add g, scale by (1-w))."""
    P = Program(3, 4, 'CM-' + variant)
    m = 3
    winv = GF4_INV[W]
    frames = {'pushes': 0, 'overwritten': {}}

    def gen(u, o, c, depth):
        if tree.is_leaf(u):
            P.emit(('add', o, leaf_add(tree, u, c, 4), ()))
            return
        frames['pushes'] += 1
        l, r = (o + 1) % 3, (o + 2) % 3
        if variant == 'scaled_add':
            for i in range(1, m + 1):
                ci = g4pow(winv, i) ^ g4pow(winv, i - 1)  # subtraction = xor in char 2
                gen(2 * u, l, ci, depth + 1)
                gen(2 * u + 1, r, ci, depth + 1)
                P.emit(('add', o, cm_poly(u, l, r, g4pow(W, i), c), (l, r)))  # m^-1 = 1 in char 2
        else:
            s1 = GF4_INV[winv ^ 1]   # (w^-1 - 1)^-1
            s2 = 1 ^ W               # (1 - w)
            for i in range(1, m + 1):
                P.emit(('scale', l, s1)); P.emit(('scale', r, s1))
                gen(2 * u, l, 1, depth + 1)
                gen(2 * u + 1, r, 1, depth + 1)
                P.emit(('scale', l, s2)); P.emit(('scale', r, s2))
                P.emit(('add', o, cm_poly(u, l, r, 1, c), (l, r)))
    gen(1, 0, 1, 0)
    P.frames = frames
    return P


# ----- Ben-Or--Cleve / BCKLS transparent program over GF(2) -----
def gen_boc(tree):
    P = Program(3, 2, 'BOC')
    frames = {'pushes': 0}

    def gen(u, o):
        if tree.is_leaf(u):
            P.emit(('add', o, leaf_add(tree, u), ()))
            return
        frames['pushes'] += 1
        l, r = (o + 1) % 3, (o + 2) % 3
        P.emit(('add', o, boc_q(u, l, r, 0), (l, r)))
        gen(2 * u, l)
        P.emit(('add', o, boc_q(u, l, r, 1), (l, r)))
        gen(2 * u + 1, r)
        P.emit(('add', o, boc_q(u, l, r, 2), (l, r)))
        gen(2 * u, l)
        P.emit(('add', o, boc_q(u, l, r, 3), (l, r)))
        gen(2 * u + 1, r)
    gen(1, 0)
    P.frames = frames
    return P


# ----- pebble plays -> register programs -----
def preorder_to_heap(h):
    """map preorder bit index (layout of pebble_marks.cpp) -> heap index"""
    mp = {}

    def rec(p, k, v):
        mp[p] = v
        if k == 0:
            return
        rec(p + 1, k - 1, 2 * v)
        rec(p + (1 << k), k - 1, 2 * v + 1)
    rec(0, h, 1)
    return mp


def gen_pebble(tree, moves, S, copy_out=False):
    """moves: list of (heap node, paid) from a play. Registers 0..S-1 are clean work slots.
    copy_out: Bennett reach-copy-reverse: extra output register S (arbitrary initial content)."""
    P = Program(S + (1 if copy_out else 0), 2, 'pebble')
    slot = {}
    free = list(range(S))
    peak = 0

    def apply(v, paid):
        nonlocal peak
        if v in slot:  # lift
            s = slot.pop(v)
            if paid:
                P.emit(('wipe', s))
            elif tree.is_leaf(v):
                P.emit(('add', s, leaf_add(tree, v), ()))
            else:
                P.emit(('add', s, peb_node(v, slot[2 * v], slot[2 * v + 1]), (slot[2 * v], slot[2 * v + 1])))
            free.append(s)
        else:
            assert not paid
            s = free.pop()
            if tree.is_leaf(v):
                P.emit(('add', s, leaf_add(tree, v), ()))
            else:
                P.emit(('add', s, peb_node(v, slot[2 * v], slot[2 * v + 1]), (slot[2 * v], slot[2 * v + 1])))
            slot[v] = s
        peak = max(peak, len(slot))
    for v, paid in moves:
        apply(v, paid)
    if copy_out:
        rs = slot[1]
        P.emit(('add', S, (lambda R, L, T, K, rs=rs: R[rs]), (rs,)))
        for v, paid in reversed(moves):
            assert not paid
            apply(v, paid)
        P.out_reg = S
    else:
        assert set(slot) == {1}, "clean play must end with the root alone"
        P.out_reg = slot[1]
    P.peak = peak
    return P


def parse_play(line, h):
    mp = preorder_to_heap(h)
    toks = line.split(':', 1)[1].split()
    return [(mp[int(t.lstrip('-'))], t.startswith('-')) for t in toks]


# ---------------- verification ----------------
def random_instances(tree, Bn, rng):
    leaves = rng.integers(0, 2, size=(Bn, tree.first_leaf), dtype=np.int8)
    tables = rng.integers(0, 2, size=(Bn, tree.N + 1, 4), dtype=np.int8)
    return leaves, tables


def coef_dict(tree, tables):
    a, b, c, d = anf(tables)
    return {u: (a[:, u], b[:, u], c[:, u], d[:, u]) for u in tree.internal()}


def verify(P, tree, leaves, tables, R0, catalytic=True, out_reg=0):
    """R0: initial register file (nregs, B). Checks out_reg gets +root, others restored (catalytic)
    or zero (clean pebbling: R0 must be zero on work registers)."""
    K = coef_dict(tree, tables)
    R = R0.copy()
    P.run(R, leaves, tables, K)
    val = true_values(tree, leaves, tables)
    ok = True
    for i in range(P.nregs):
        exp = R0[i] ^ val[:, 1] if i == out_reg else R0[i]
        ok &= bool(np.all(R[i] == exp))
    return ok


# ----- hybrid: BOC on the top k levels, Bennett reach-copy-reverse below, in W clean slots -----
def gen_hybrid(tree, k, W, reach_moves):
    """reach_moves: list of (heap index relative to a subtree root = 1, paid) for a zero-mark reach
    play on a height-(h-k) tree in W slots. Registers 0,1,2 catalytic (arbitrary), 3..3+W-1 clean."""
    P = Program(3 + W, 2, f'hybrid k={k} W={W}')
    frames = {'pushes': 0}

    def sub(v, o):  # Bennett: reach, copy into R[o], reverse; work slots 3..3+W-1
        slot, free = {}, list(range(3, 3 + W))
        def glob(j):
            dd = j.bit_length() - 1
            return v * (1 << dd) + (j - (1 << dd))
        def tog(j):
            g = glob(j)
            if j in slot:
                s = slot.pop(j); free.append(s); placing = False
            else:
                s = free.pop(); placing = True
            if tree.is_leaf(g):
                P.emit(('add', s, leaf_add(tree, g), ()))
            else:
                a, b = slot[2 * j], slot[2 * j + 1]
                P.emit(('add', s, peb_node(g, a, b), (a, b)))
            if placing:
                slot[j] = s
        for j, paid in reach_moves:
            assert not paid
            tog(j)
        rs = slot[1]
        P.emit(('add', o, (lambda R, L, T, K, rs=rs: R[rs]), (rs,)))
        for j, paid in reversed(reach_moves):
            tog(j)
        assert not slot

    def gen(u, o, depth):
        if depth == k:
            if tree.is_leaf(u):
                P.emit(('add', o, leaf_add(tree, u), ()))
            else:
                sub(u, o)
            return
        frames['pushes'] += 1
        l, r = (o + 1) % 3, (o + 2) % 3
        P.emit(('add', o, boc_q(u, l, r, 0), (l, r))); gen(2 * u, l, depth + 1)
        P.emit(('add', o, boc_q(u, l, r, 1), (l, r))); gen(2 * u + 1, r, depth + 1)
        P.emit(('add', o, boc_q(u, l, r, 2), (l, r))); gen(2 * u, l, depth + 1)
        P.emit(('add', o, boc_q(u, l, r, 3), (l, r))); gen(2 * u + 1, r, depth + 1)
    gen(1, 0, 0)
    P.frames = frames
    return P
