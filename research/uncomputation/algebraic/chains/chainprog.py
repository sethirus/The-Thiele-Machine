"""Catalytic register programs for the chain x_{i+1} = f_{i+1}(x_i), x_0 in [k], f_i:[k]->[k] read-only tables.
Output: x_n added (XOR) into an output register.

Cost model (as in research/uncomputation/algebraic): one op = R_t <- R_t + g(<=2 other registers, <=1 input item);
'wipe' R_t <- 0 is the only irreversible op.  Input items: x_0, or one whole table f_i.
Registers are bit-vectors (addition = XOR); GF(4) registers use the 2-bit code (GF(4)+ = XOR).
"""
import numpy as np

# ---------- GF(4): 0,1,2=w,3=w+1 ----------
GF4_MUL = np.array([[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]], dtype=np.int64)
GF4_INV = {1: 1, 2: 3, 3: 2}
def g4pow(x, e):
    r = 1
    for _ in range(e % 3):
        r = int(GF4_MUL[r, x])
    return r

class Prog:
    def __init__(self, widths, name):
        self.widths = list(widths)      # bits per register
        self.ins = []
        self.name = name
    def emit(self, t, fn, reads, item):
        assert t not in reads and len(reads) <= 2 and len(set(reads)) == len(reads)
        self.ins.append((t, fn, tuple(reads), item))
    def counts(self):
        return dict(ops=len(self.ins), erasures=getattr(self, "wipes", 0), reg_bits=sum(self.widths), regs=len(self.widths),
                    max_reads=max(len(r) for _, _, r, _ in self.ins),
                    bit_updates=sum(self.widths[t] for t, _, _, _ in self.ins))
    def run(self, R, x0, Fs):
        """R: list of int64 arrays shape (w_r, B) of bits (or GF4 codes for 'gf4' programs)."""
        for t, fn, reads, item in self.ins:
            R[t] = R[t] ^ fn(R, x0, Fs)
        return R

# ================= representations of functions [k]->[k] as GF(2) bit vectors ==================
class Affine2:
    """k=2: f(x) = a + b x;  bits (a, b).  Composition g o f: a = a_g + b_g a_f, b = b_g b_f (bilinear+linear)."""
    k = 2; w = 2; b = 1
    @staticmethod
    def enc(tab):              # tab: (B, k) values
        return np.stack([tab[:, 0], tab[:, 0] ^ tab[:, 1]]).astype(np.int64)
    @staticmethod
    def bil(X, Y):             # B(X,Y)
        return np.stack([X[1] & Y[0], X[1] & Y[1]])
    @staticmethod
    def linL(X):
        return np.stack([X[0], np.zeros_like(X[0])])
    @staticmethod
    def linR(Y):
        return np.zeros_like(Y)
    @staticmethod
    def readout(X, x0):        # linear in X given x0: F(x0) = a + b x0 ; returns (b_out, B)
        return (X[0] ^ (X[1] & x0))[None, :]
    @staticmethod
    def const_enc(x0):         # constant function x0
        return np.stack([x0, np.zeros_like(x0)]).astype(np.int64)

class Matrix:
    """general k: one-hot k x k matrix M[y][x] = [f(x)=y] (w = k^2 bits).  M_{g o f} = M_g M_f over GF(2)."""
    def __init__(self, k):
        self.k = k; self.w = k * k; self.b = max(1, int(np.ceil(np.log2(k))))
    def enc(self, tab):
        k = self.k; B = tab.shape[0]
        M = np.zeros((k, k, B), dtype=np.int64)
        for x in range(k):
            for y in range(k):
                M[y, x] = (tab[:, x] == y)
        return M.reshape(k * k, B)
    def bil(self, X, Y):
        k = self.k
        Xm = X.reshape(k, k, -1); Ym = Y.reshape(k, k, -1)
        return (np.einsum('zyB,yxB->zxB', Xm, Ym) & 1).reshape(k * k, -1)
    def linL(self, X): return np.zeros_like(X)
    def linR(self, Y): return np.zeros_like(Y)
    def readout(self, X, x0):  # binary code of z with M[z][x0]=1 : linear in X
        k = self.k; Xm = X.reshape(k, k, -1); B = X.shape[1]
        col = Xm[:, x0, np.arange(B)]            # (k, B): column x0
        out = np.zeros((self.b, B), dtype=np.int64)
        for z in range(k):
            for t in range(self.b):
                if (z >> t) & 1:
                    out[t] ^= col[z]
        return out
    def const_enc(self, x0):
        tab = np.repeat(x0[:, None], self.k, axis=1)
        return self.enc(tab)

# ================= balanced composition tree, Ben-Or--Cleve on bilinear nodes ==================
def gen_tree(rep, n, top='linear'):
    """registers 0,1,2: width rep.w (catalytic); top='linear': register 3 = output (rep.b bits),
    O += readout(R0); R0 += F; O += readout(R0); R0 += F.
    top='constleaf': root = F o const_{x0}; output = register 0 (gets enc(const x_n))."""
    w = rep.w
    P = Prog([w, w, w] + ([rep.b] if top == 'linear' else []), f'tree-BOC {type(rep).__name__} k={rep.k} top={top}')
    def leaf(o, item):
        if item == 'x0':
            P.emit(o, lambda R, x0, Fs: rep.const_enc(x0), (), 'x0')
        else:
            i = item
            P.emit(o, lambda R, x0, Fs, i=i: rep.enc(Fs[:, i - 1]), (), f'f{i}')
    def node(leaves, o):
        """leaves: list of items in application order (first applied first). adds enc(composition) to R[o]."""
        if len(leaves) == 1:
            leaf(o, leaves[0]); return
        l, r = (o + 1) % 3, (o + 2) % 3
        if top == 'constleaf' and leaves[0] == 'x0':
            inner, outer = leaves[:1], leaves[1:]
        else:
            h = len(leaves) // 2
            inner, outer = leaves[:h], leaves[h:]       # left child = outer function g, right = inner f
        q00 = lambda R, x0, Fs, l=l, r=r: rep.bil(R[l], R[r]) ^ rep.linL(R[l]) ^ rep.linR(R[r])
        q10 = lambda R, x0, Fs, l=l, r=r: rep.bil(R[l], R[r]) ^ rep.linL(R[l])
        q11 = lambda R, x0, Fs, l=l, r=r: rep.bil(R[l], R[r])
        q01 = lambda R, x0, Fs, l=l, r=r: rep.bil(R[l], R[r]) ^ rep.linR(R[r])
        P.emit(o, q00, (l, r), None); node(outer, l)
        P.emit(o, q10, (l, r), None); node(inner, r)
        P.emit(o, q11, (l, r), None); node(outer, l)
        P.emit(o, q01, (l, r), None); node(inner, r)
    fs = list(range(1, n + 1))
    if top == 'linear':
        ro = lambda R, x0, Fs: rep.readout(R[0], x0)
        P.emit(3, ro, (0,), 'x0'); node(fs, 0)
        P.emit(3, ro, (0,), 'x0'); node(fs, 0)
        P.out = 3
    else:
        node(['x0'] + fs, 0)
        P.out = 0
    return P

# ================= direct (naive) catalytic evaluation along the chain ==================
def gen_direct_k2(n):
    """k=2, two 1-bit registers. x_i = a_i + b_i x_{i-1}. D(n) = 2D(n-1)+2, D(0)=1."""
    P = Prog([1, 1], 'direct k=2 GF(2)')
    def gen(i, o):
        if i == 0:
            P.emit(o, lambda R, x0, Fs: x0[None, :].astype(np.int64), (), 'x0'); return
        X = 1 - o
        def q0(R, x0, Fs, i=i, X=X):
            a = Fs[:, i - 1, 0]; b = Fs[:, i - 1, 0] ^ Fs[:, i - 1, 1]
            return (a ^ (b & R[X][0]))[None, :]
        def q1(R, x0, Fs, i=i, X=X):
            b = Fs[:, i - 1, 0] ^ Fs[:, i - 1, 1]
            return (b & R[X][0])[None, :]
        P.emit(o, q0, (X,), f'f{i}'); gen(i - 1, X)
        P.emit(o, q1, (X,), f'f{i}'); gen(i - 1, X)
    gen(n, 0); P.out = 0
    return P

def gf4_interp_table(tab):
    """tab: (B,3) values in {0,1,2} = GF(4) codes {0,1,w}. Returns (B,4): the degree<=2 interpolant
    through points 0,1,w evaluated at all four field elements."""
    pts = [0, 1, 2]
    B = tab.shape[0]
    out = np.zeros((B, 4), dtype=np.int64)
    for z in range(4):
        acc = np.zeros(B, dtype=np.int64)
        for j, pj in enumerate(pts):
            # Lagrange basis l_j(z) = prod_{m!=j} (z - p_m)/(p_j - p_m)  (char 2: minus = xor)
            num, den = 1, 1
            for m, pm in enumerate(pts):
                if m == j: continue
                num = int(GF4_MUL[num, z ^ pm]); den = int(GF4_MUL[den, pj ^ pm])
            lj = int(GF4_MUL[num, GF4_INV[den]])
            acc ^= GF4_MUL[lj, tab[:, j]]
        out[:, z] = acc
    return out

def gen_direct_k3_cm(n):
    """k=3 over GF(4) (values 0,1,w), Cook--Mertz with m=3 cube roots of unity; two GF(4) registers (4 bits).
    D(n) = 3 D(n-1) + 3, D(0)=1."""
    P = Prog([2, 2], 'direct k=3 CM/GF(4)')  # register widths in bits; contents are GF(4) codes, shape (1,B)
    W = 2; winv = GF4_INV[W]
    def gen(i, o, c):
        if i == 0:
            P.emit(o, lambda R, x0, Fs, c=c: GF4_MUL[c, x0][None, :], (), 'x0'); return
        X = 1 - o
        for t in range(1, 4):
            ct = g4pow(winv, t) ^ g4pow(winv, t - 1)
            gen(i - 1, X, ct)
            wt = g4pow(W, t)
            def q(R, x0, Fs, i=i, X=X, wt=wt, c=c):
                T = gf4_interp_table(Fs[:, i - 1])
                arg = GF4_MUL[wt, R[X][0]]
                return GF4_MUL[c, T[np.arange(T.shape[0]), arg]][None, :]
            P.emit(o, q, (X,), f'f{i}')
    gen(n, 0, 1); P.out = 0
    return P

def gen_direct_b2(n):
    """any k<=4 (b=2 bits), three 2-bit registers: f_i viewed as binary node f(u of left copy, v of right copy),
    BOC with both children = x_{i-1}.  D(n) = 4D(n-1)+4, D(0)=1."""
    P = Prog([2, 2, 2], 'direct b=2 BOC')
    def anf(Fs, i):   # per output bit t: f(u,v)_t = a + b u + c v + d uv ; x = u + 2v
        T = Fs[:, i - 1]   # (B,4) values (for k<4 pad)
        bits = lambda x: np.stack([(T[:, x] >> 0) & 1, (T[:, x] >> 1) & 1])   # (2,B)
        f00, f10, f01, f11 = bits(0), bits(1), bits(2), bits(3)
        return f00, f00 ^ f10, f00 ^ f01, f00 ^ f10 ^ f01 ^ f11
    def gen(i, o):
        if i == 0:
            P.emit(o, lambda R, x0, Fs: np.stack([x0 & 1, (x0 >> 1) & 1]).astype(np.int64), (), 'x0'); return
        l, r = (o + 1) % 3, (o + 2) % 3
        def mk(kind, i=i, l=l, r=r):
            def q(R, x0, Fs):
                a, b, c, d = anf(Fs, i)
                u = R[l][0]; v = R[r][1]
                val = d & (u & v)
                if kind in ('00', '10'): val = val ^ (b & u)
                if kind in ('00', '01'): val = val ^ (c & v)
                if kind == '00': val = val ^ a
                return val
            return q
        P.emit(o, mk('00'), (l, r), f'f{i}'); gen(i - 1, l)
        P.emit(o, mk('10'), (l, r), f'f{i}'); gen(i - 1, r)
        P.emit(o, mk('11'), (l, r), f'f{i}'); gen(i - 1, l)
        P.emit(o, mk('01'), (l, r), f'f{i}'); gen(i - 1, r)
    gen(n, 0); P.out = 0
    return P

# ================= pebbling plays as register programs ==================
def gen_pebble(moves, S, b, k):
    """moves: list of (square j, 'place'|'lift'|'wipe'). S slots of b bits, start zero."""
    if S < 2 or k < 2 or b != (k - 1).bit_length():
        raise ValueError("the one-item translation requires at least two slots of the code width")
    P = Prog([b] * S, f'pebble S={S}')
    slot = {}; free = list(range(S))[::-1]; wipes = 0
    for j, kind in moves:
        if kind == 'wipe':
            s = slot.pop(j); free.append(s); wipes += 1
            P.ins.append((s, 'WIPE', (), None)); continue
        if kind == 'place':
            s = free.pop(); slot[j] = s
        else:
            s = slot.pop(j); free.append(s)
        if j == 1:
            # A gate may consult f1 OR x0. Borrow one bit of a different
            # slot, even if occupied. Toggle and restore it for each name.
            h = (s + 1) % S
            for i in range(1, k):
                def read(base, i=i, h=h):
                    def step(R, x0, Fs):
                        diff = Fs[:, 0, 0] ^ Fs[:, 0, i]
                        y = diff * R[h][0]
                        if base:
                            y ^= Fs[:, 0, 0]
                        return np.stack([(y >> t) & 1 for t in range(b)])
                    return step

                def flip(R, x0, Fs, i=i):
                    change = np.zeros((b, len(x0)), dtype=np.int64)
                    change[0] = x0 == i
                    return change

                P.emit(s, read(i == 1), (h,), 'f1')
                P.emit(h, flip, (), 'x0')
                P.emit(s, read(False), (h,), 'f1')
                P.emit(h, flip, (), 'x0')
        else:
            p = slot[j - 1]
            def fn(R, x0, Fs, j=j, p=p, b=b):
                xv = sum(R[p][t] << t for t in range(b))
                y = Fs[:, j - 1][np.arange(len(xv)), xv]
                return np.stack([(y >> t) & 1 for t in range(b)])
            P.emit(s, fn, (p,), f'f{j}')
    P.wipes = wipes; P.final_slot = slot
    return P

def run_with_wipes(P, R, x0, Fs):
    for t, fn, reads, item in P.ins:
        if fn == 'WIPE':
            R[t] = np.zeros_like(R[t])
        else:
            R[t] = R[t] ^ fn(R, x0, Fs)
    return R

# ================= truth & verification ==================
def truth(x0, Fs):
    x = x0.copy()
    for i in range(Fs.shape[1]):
        x = Fs[:, i][np.arange(len(x)), x]
    return x

def encode_value(P, x, rep=None):
    """the vector that should be added to the output register."""
    if P.name.startswith('direct k=3'):
        return x[None, :].astype(np.int64)
    w = P.widths[P.out]
    if rep is not None and P.out == 0 and len(P.widths) == 3 and P.name.startswith('tree'):
        return rep.const_enc(x)
    return np.stack([(x >> t) & 1 for t in range(w)]).astype(np.int64)

def verify(P, x0, Fs, R0, rep=None):
    R = [r.copy() for r in R0]
    P.run(R, x0, Fs)
    x = truth(x0, Fs)
    ok = True
    for i in range(len(R)):
        exp = R0[i] ^ encode_value(P, x, rep) if i == P.out else R0[i]
        ok &= bool(np.array_equal(R[i], exp))
    return ok


def gen_two_reads(k, n):
    """Direct chain with two (k-1)-bit registers. Each call can swap their roles.

    The root adds a zero-padded binary number. Every other call adds the
    fixed code 0, e1, ..., e_(k-1). Each emitted gate consults one item.
    """
    if k < 2 or n < 0:
        raise ValueError("expected k >= 2 and n >= 0")
    width = k - 1
    prog = Prog([width, width], f'two reads k={k}')
    prog.out = 0

    def emit(i, dst, binary):
        def encode(x):
            if binary:
                return np.stack([(x >> j) & 1 for j in range(width)])
            return np.stack([x == j for j in range(1, k)]).astype(np.int64)

        if i == 0:
            prog.emit(dst, lambda R, x0, Fs: encode(x0), (), 'x0')
            return
        src = 1 - dst

        def gate(include_base):
            def step(R, x0, Fs):
                table = Fs[:, i-1]
                base = encode(table[:, 0])
                result = base.copy() if include_base else np.zeros_like(base)
                for j in range(1, k):
                    result ^= (base ^ encode(table[:, j])) & R[src][j-1]
                return result
            return step

        prog.emit(dst, gate(True), (src,), f'f{i}')
        emit(i-1, src, False)
        prog.emit(dst, gate(False), (src,), f'f{i}')
        emit(i-1, src, False)

    emit(n, 0, True)
    return prog
