"""Ben-Or--Cleve with ONE-BIT registers on the composition tree of the chain (formula version).
Every register is 1 bit. Ops: R_o += R_l*R_r (2 registers), R_o += [item predicate]*R_l (1 register + 1 input item),
R_o += [item predicate] (1 input item).  No wipes.
 * 'mat'  : general k.  E_seg(z,x) = [F_seg(x) = z] = XOR_y E_outer(z,y) AND E_inner(y,x);
            output bit t of x_n = XOR_{z: bit t of z} XOR_y [x0=y] AND E_F(z,y).
            Registers: b>=2: b output bits + 1 helper (output bits serve as each other's catalysts) = b+1 bits;
                       b=1: 3 bits.
 * 'aff'  : k=2.  f(x) = a + b x; A_seg = A_outer + B_outer*A_inner, B_seg = B_outer*B_inner; x_n = A + B*x0. 3 bits.
"""
import numpy as np, functools
if __package__:
    from . import chainprog as cp
else:
    import chainprog as cp

def regs_for(b):
    return b + 1 if b >= 2 else 3

def validate(k, n, mode):
    if k < 2 or n < 1 or mode not in ('aff', 'mat') or (mode == 'aff' and k != 2):
        raise ValueError("expected k >= 2, n >= 1, and mat or binary aff")


class Gen:
    def __init__(self, k, n, mode, emit=True):
        validate(k, n, mode)
        self.k, self.n, self.mode = k, n, mode
        self.b = (k - 1).bit_length()
        self.nregs = regs_for(self.b)
        self.P = cp.Prog([1] * self.nregs, f'1-bit BOC {mode} k={k}') if emit else None
        self.count = 0
    def op(self, o, fn, reads, item):
        self.count += 1
        if self.P is not None:
            self.P.emit(o, fn, reads, item)
    # --- primitive ops ---
    def q_prod(self, o, l, r):
        self.op(o, lambda R, x0, Fs, l=l, r=r: R[l] & R[r], (l, r), None)
    def q_leafprod(self, o, l, pred, item):
        self.op(o, lambda R, x0, Fs, l=l, pred=pred: (pred(x0, Fs).astype(np.int64)[None, :]) & R[l], (l,), item)
    def q_leaf(self, o, pred, item):
        self.op(o, lambda R, x0, Fs, pred=pred: pred(x0, Fs).astype(np.int64)[None, :], (), item)
    # --- AND helpers ---
    def AND(self, o, l, r, genL, genR):      # generic: genL(target, c1, c2) adds left value
        self.q_prod(o, l, r); genL(l, o, r)
        self.q_prod(o, l, r); genR(r, o, l)
        self.q_prod(o, l, r); genL(l, o, r)
        self.q_prod(o, l, r); genR(r, o, l)
    def AND_leaf(self, o, l, r, pred, item, gen):   # leaf AND subformula
        self.q_leafprod(o, l, pred, item); gen(l, o, r)
        self.q_leafprod(o, l, pred, item); gen(l, o, r)
    # --- matrix-entry formula ---
    def E(self, lo, hi, z, x, o, l, r):
        if lo == hi:
            self.q_leaf(o, lambda x0, Fs, i=lo, z=z, x=x: Fs[:, i - 1, x] == z, f'f{lo}'); return
        mid = (lo + hi) // 2       # inner = lo..mid (applied first), outer = mid+1..hi
        for y in range(self.k):
            gout = lambda t, c1, c2, y=y: self.E(mid + 1, hi, z, y, t, c1, c2)
            if mid == lo:
                self.AND_leaf(o, l, r, lambda x0, Fs, i=lo, y=y, x=x: Fs[:, i - 1, x] == y, f'f{lo}', gout)
            else:
                gin = lambda t, c1, c2, y=y: self.E(lo, mid, y, x, t, c1, c2)
                self.AND(o, l, r, gout, gin)
    # --- affine (k=2) formula ---
    def Bf(self, lo, hi, o, l, r):
        if lo == hi:
            self.q_leaf(o, lambda x0, Fs, i=lo: Fs[:, i - 1, 0] ^ Fs[:, i - 1, 1], f'f{lo}'); return
        mid = (lo + hi) // 2
        gout = lambda t, c1, c2: self.Bf(mid + 1, hi, t, c1, c2)
        if mid == lo:
            self.AND_leaf(o, l, r, lambda x0, Fs, i=lo: Fs[:, i - 1, 0] ^ Fs[:, i - 1, 1], f'f{lo}', gout)
        else:
            self.AND(o, l, r, gout, lambda t, c1, c2: self.Bf(lo, mid, t, c1, c2))
    def Af(self, lo, hi, o, l, r):
        if lo == hi:
            self.q_leaf(o, lambda x0, Fs, i=lo: Fs[:, i - 1, 0], f'f{lo}'); return
        mid = (lo + hi) // 2
        self.Af(mid + 1, hi, o, l, r)
        gout = lambda t, c1, c2: self.Bf(mid + 1, hi, t, c1, c2)
        if mid == lo:
            self.AND_leaf(o, l, r, lambda x0, Fs, i=lo: Fs[:, i - 1, 0], f'f{lo}', gout)
        else:
            self.AND(o, l, r, gout, lambda t, c1, c2: self.Af(lo, mid, t, c1, c2))
    # --- top ---
    def build(self):
        n, k, b = self.n, self.k, self.b
        if self.mode == 'aff':
            assert k == 2
            o, l, r = 0, 1, 2
            self.Af(1, n, o, l, r)
            self.AND_leaf(o, l, r, lambda x0, Fs: x0 == 1, 'x0', lambda t, c1, c2: self.Bf(1, n, t, c1, c2))
            outs = [0]
        else:
            outs = list(range(b))
            for t in range(b):
                o = t
                others = [i for i in range(self.nregs) if i != o][:2]
                l, r = others
                for z in range(k):
                    if not (z >> t) & 1: continue
                    for y in range(k):
                        self.AND_leaf(o, l, r, lambda x0, Fs, y=y: x0 == y, 'x0',
                                      lambda tt, c1, c2, z=z, y=y: self.E(1, n, z, y, tt, c1, c2))
        if self.P is not None:
            self.P.outs = outs
        return self

# ---- closed-form op counts (mirror the generator) ----
def count_ops(k, n, mode):
    validate(k, n, mode)
    b = (k - 1).bit_length()
    # mid = (lo + hi)//2 gives the inner (first applied) child
    # the extra table. Only a single inner table enables AND_leaf.
    @functools.lru_cache(None)
    def CE(L):
        if L == 1: return 1
        if L == 2: return 4 * k
        outer = L // 2
        return k * (4 + 2 * CE(outer) + 2 * CE(L - outer))
    @functools.lru_cache(None)
    def CB(L):
        if L == 1: return 1
        if L == 2: return 4
        outer = L // 2
        return 4 + 2 * CB(outer) + 2 * CB(L - outer)
    @functools.lru_cache(None)
    def CA(L):
        if L == 1: return 1
        if L == 2: return 5
        outer = L // 2
        return CA(outer) + 4 + 2 * CB(outer) + 2 * CA(L - outer)
    if mode == 'aff':
        return CA(n) + 2 + 2 * CB(n)
    tot = 0
    for t in range(b):
        nz = sum(1 for z in range(k) if (z >> t) & 1)
        tot += nz * k * (2 + 2 * CE(n))
    return tot

def verify(P, x0, Fs, R0):
    R = [r.copy() for r in R0]
    P.run(R, x0, Fs)
    x = cp.truth(x0, Fs)
    ok = True
    for i in range(len(R)):
        exp = R0[i]
        if i in P.outs:
            exp = R0[i] ^ ((x >> P.outs.index(i)) & 1)[None, :]
        ok &= bool(np.array_equal(R[i], exp))
    return ok
