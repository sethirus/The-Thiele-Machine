"""Chains in O(log k + log n) bits, polynomial time, no erasures: an Euler tour of the chain's
configuration tree (the idea of Lange, McKenzie and Tapp's reversible simulation), made oblivious
(fixed reads), of fixed length (a full cycle), and catalytic (a counter mod K).  See logspace.md.

Chain: x_0 in [k], x_i = f_i(x_{i-1}), i = 1..n, tables f_i read-only.  Values are padded to
K = 2^b, b = max(1, ceil(log2 k)), with f_i(y) = y for y >= k (any extension would do).

Registers are integers mod 2^w (w = width in bits).  Two instruction sets:

  strict   ('add', t, reads, item, g):  R_t <- R_t + g(R_reads, item)  mod 2^{w_t},
           t not in reads, |reads| <= 2, item in {None, 'x0', ('f', j)}.  This is the instruction set
           of research/uncomputation/algebraic (additions; one input item per operation).
  general  additionally ('perm', t, reads, item, p):  R_t <- p(R_t, R_reads, item), where for every value
           of the reads and the item, p(., ...) is a permutation of [2^{w_t}] (checked by the verifier).
           'add' is the special case p = translation; the tree study's scaling R_t <- a R_t is another.

No instruction erases: there is no 'wipe' in either set, and every operation is a bijection of the
register file.  The program is straight-line: which registers and which input item each operation
reads is fixed in advance (the verifier passes an operation nothing but its own item).

Program (n >= 1):  registers D (dart and phase, w_D = b + 2 + ceil(log2(n+1)) bits), C (b bits),
O (output, b bits) and, in the original strict program only, a temporary U (w_D bits) that must start at 0.
  repeat L = 2^(w_D - 1) times:
      O += s(phi) * C * ([dart = (0, x0, up)] - [dart = (n, 0, up)])      (reads D, C, item x0)
      C += [dart = (n, z, up) for some z]                                (reads D)
      one tour step: Pi_1, ..., Pi_n                                     (each reads one table f_j)
  O += phi                                                               (reads D)
Result, for every starting content of D, C, O (and U = 0 in the strict set): D, C (and U) end as they
started and O ends as O + x_n mod K.
"""
import math
import numpy as np


def params(n, k):
    b = max(1, math.ceil(math.log2(k)))
    K = 2 ** b
    lg = math.ceil(math.log2(n + 1)) if n >= 1 else 0
    Np = 2 ** lg                      # levels 0..Np-1; levels > n are dummy children of the super-root
    wD = b + 2 + lg
    L = 2 ** (wD - 1)                 # number of darts = 2 * (Np*K) = length of the Euler tour
    return dict(k=k, b=b, K=K, lg=lg, Np=Np, wD=wD, L=L)


# ---------------- the tour ----------------
def dcode(i, y, d, K):
    """dart index: d = 0 down into (i, y), d = 1 up out of (i, y)"""
    return d + 2 * (y + K * i)


def _blank(B, nc):
    return np.tile(np.arange(nc), (B, 1))


def _setpair(P, src_dart, dst_dart):
    """Pi: (src, phi=0) -> (dst, phi=1) and (dst, 1) -> (src, 0); src_dart, dst_dart: (B, m) arrays"""
    s0 = 2 * src_dart
    d1 = 2 * dst_dart + 1
    np.put_along_axis(P, s0, d1, axis=1)
    np.put_along_axis(P, d1, s0, axis=1)


def _comp(Q, P):
    """Q o P"""
    return np.take_along_axis(Q, P, axis=1)


def _inverse(P):
    Iv = np.empty_like(P)
    np.put_along_axis(Iv, P, np.broadcast_to(np.arange(P.shape[1]), P.shape).copy(), axis=1)
    return Iv


def table_free_pis(B, n, K, Np):
    """Pi_0, Pi_* and the phase flip: permutations of the D register that read no input."""
    nc = 4 * Np * K
    ys = np.arange(K)
    P0 = _blank(B, nc)                     # (0, y, down) -> (0, y, up): level 0 has no children
    _setpair(P0, np.tile(dcode(0, ys, 0, K), (B, 1)), np.tile(dcode(0, ys, 1, K), (B, 1)))
    Ps = _blank(B, nc)                     # super-root: child up -> next child down; dummy down -> up
    srcs, dsts = [], []
    order = [(i, y) for i in range(n, Np) for y in range(K)]
    for idx, (i, y) in enumerate(order):
        ni, ny = order[(idx + 1) % len(order)]
        srcs.append(dcode(i, y, 1, K)); dsts.append(dcode(ni, ny, 0, K))
        if i > n:
            srcs.append(dcode(i, y, 0, K)); dsts.append(dcode(i, y, 1, K))
    _setpair(Ps, np.tile(np.array(srcs), (B, 1)), np.tile(np.array(dsts), (B, 1)))
    flip = np.tile(np.arange(nc) ^ 1, (B, 1))
    return P0, Ps, flip


def level_pi(f, j, K, Np):
    """Pi_j from the single table f = f_j, shape (B, K).  Darts A_j = {(j, y, down), (j-1, y, up)}."""
    B = f.shape[0]
    nc = 4 * Np * K
    ys = np.arange(K)
    hit = f[:, None, :] == ys[None, :, None]             # hit[b, y, y'] : f(y') = y
    minch = np.where(hit.any(axis=2), hit.argmax(axis=2), -1)          # least child of value y
    same = f[:, :, None] == f[:, None, :]
    later = same & (ys[None, None, :] > ys[None, :, None])
    nsib = np.where(later.any(axis=2), later.argmax(axis=2), -1)       # next sibling of y
    P = _blank(B, nc)
    src = np.tile(dcode(j, ys, 0, K), (B, 1))
    dst = np.where(minch >= 0, dcode(j - 1, np.maximum(minch, 0), 0, K), dcode(j, ys, 1, K)[None, :])
    _setpair(P, src, dst)
    src = np.tile(dcode(j - 1, ys, 1, K), (B, 1))
    dst = np.where(nsib >= 0, dcode(j - 1, np.maximum(nsib, 0), 0, K), dcode(j, f, 1, K))
    _setpair(P, src, dst)
    return P


def merged_pi(f, j, n, K, Np):
    """the permutation one tour-step operation applies for table j:
    Pi_1 o Pi_0 for j = 1, flip o Pi_* o Pi_n for j = n (all four for n = 1), Pi_j otherwise."""
    B = f.shape[0]
    P = level_pi(f, j, K, Np)
    if j == 1 or j == n:
        P0, Ps, flip = table_free_pis(B, n, K, Np)
        if j == 1:
            P = _comp(P, P0)
        if j == n:
            P = _comp(flip, _comp(Ps, P))
    return P


class Cache:
    """per-item cache: an op reading f_j computes its permutation from that item alone"""
    def __init__(self, n, K, Np):
        self.n, self.K, self.Np = n, K, Np
        self.store = {}

    def get(self, f, j):
        key = (id(f), j)
        if key not in self.store:
            if len(self.store) > 4 * self.n + 8:
                self.store.clear()
            P = merged_pi(f, j, self.n, self.K, self.Np).astype(np.int32)
            self.store[key] = (f, P, _inverse(P))      # keep f alive so its id is not reused
        return self.store[key][1:]


# ---------------- programs ----------------
class Program:
    def __init__(self, widths, name):
        self.widths = dict(widths)
        self.ops = []
        self.name = name

    def emit(self, kind, t, reads, item, fn):
        assert kind in ('add', 'perm')
        assert t not in reads and len(reads) <= 2 and len(set(reads)) == len(reads)
        assert item is None or item == 'x0' or (item[0] == 'f')
        self.ops.append((kind, t, tuple(reads), item, fn))

    def counts(self):
        return dict(ops=len(self.ops), erasures=sum(1 for o in self.ops if o[0] == 'wipe'),
                    room_bits=sum(self.widths.values()), regs=len(self.widths),
                    perm_ops=sum(1 for o in self.ops if o[0] == 'perm'),
                    max_reads=max(len(o[2]) for o in self.ops),
                    pc_bits=math.ceil(math.log2(len(self.ops) + 1)))


def swap_partners(permutation):
    """One row per instance. At i, exchange the values i and partner[i]."""
    values = permutation.copy()
    batch, m = values.shape
    rows = np.arange(batch)
    positions = np.argsort(values, axis=1)
    if not np.all(np.take_along_axis(values, positions, axis=1) == np.arange(m)):
        raise ValueError("expected a permutation")
    partners = np.empty_like(values)
    for i in range(m):
        old = values[:, i].copy()
        where = positions[:, i].copy()
        partners[:, i] = old
        values[rows, where] = old
        positions[rows, old] = where
        values[:, i] = positions[:, i] = i
    return partners


def borrowed_step(program, item, partners):
    """Emit all 7m additions, even for pairs that do nothing on some inputs."""
    half = 1 << (program.widths['C'] - 1)
    for i in reversed(range(1 << program.widths['D'])):
        def amount(c, table, i=i):
            other = partners(table)[:, i:i+1]
            return (i - other) * (c >= half)

        def negative(c, table, amount=amount):
            return -amount(c, table)

        def flip_at_i(d, table, i=i):
            other = partners(table)[:, i:i+1]
            return half * ((i != other) & (d == i))

        def flip_other(d, table, i=i):
            other = partners(table)[:, i:i+1]
            return half * ((i != other) & (d == other))

        def restore(d, table, i=i):
            other = partners(table)[:, i:i+1]
            return half * ((d == i) ^ (d == other))

        for shift, flip, undo in ((amount, flip_at_i, negative), (negative, flip_other, amount)):
            program.emit('add', 'D', ('C',), item, shift)
            program.emit('add', 'C', ('D',), item, flip)
            program.emit('add', 'D', ('C',), item, undo)
        program.emit('add', 'C', ('D',), item, restore)


def gen(n, k, model='general', drop=None, steps=None, fix=True, cwidth=None):
    """model: 'general' (catalytic, D/C/O) or 'strict' (additions only, temporary U must start at 0).
    The dirty program uses only additions with no U and borrows the high bit of C.
    drop / steps / fix / cwidth exist only for the negative controls."""
    p = params(n, k)
    b, K, Np, wD, L = p['b'], p['K'], p['Np'], p['wD'], p['L']
    cw = b if cwidth is None else cwidth
    widths = [('D', wD), ('C', cw), ('O', b)] + ([('U', wD)] if model == 'strict' else [])
    P = Program(widths, f'euler-tour {model} n={n} k={k}')
    cache = Cache(n, K, Np)
    asc_lo, asc_hi = dcode(n, 0, 1, K), dcode(n, K - 1, 1, K)
    A0 = dcode(n, 0, 1, K)

    def ev_O(H, C, x0):
        dart, phi = H >> 1, H & 1
        ind = (dart == dcode(0, x0, 1, K)).astype(np.int64) - (dart == A0).astype(np.int64)
        return (1 - 2 * phi) * C * ind

    def ev_C(H):
        dart = H >> 1
        return ((dart >= asc_lo) & (dart <= asc_hi) & ((dart & 1) == 1)).astype(np.int64)

    def pi_perm(j):
        return lambda Dv, f: np.take_along_axis(cache.get(f, j)[0], Dv, axis=1)

    def pi_fwd(j):
        return lambda S, f: np.take_along_axis(cache.get(f, j)[0], S, axis=1)

    def pi_back(j):
        return lambda T, f: -np.take_along_axis(cache.get(f, j)[1], T, axis=1)

    # A fixed block can be shared across rounds by the Python generator.
    # Each function of an input item is evaluated from that item alone.
    steps_by_level = {}
    def borrowed(j):
        if j not in steps_by_level:
            block = Program(P.widths, 'borrow')
            memo = {}
            def partners(table):
                # Cache pure table evaluations only, never a register reading.
                if memo.get('item') is not table:
                    memo['pairs'] = swap_partners(cache.get(table, j)[0])
                    memo['item'] = table
                return memo['pairs']
            borrowed_step(block, ('f', j), partners)
            steps_by_level[j] = block.ops
        return steps_by_level[j]

    holder = 'D'
    nsteps = L if steps is None else steps
    for s in range(nsteps):
        P.emit('add', 'O', (holder, 'C'), 'x0', ev_O)
        P.emit('add', 'C', (holder,), None, ev_C)
        for j in range(1, n + 1):
            if model == 'general':
                P.emit('perm', 'D', (), ('f', j), pi_perm(j))
            elif model == 'dirty':
                P.ops.extend(borrowed(j))
            else:
                other = 'U' if holder == 'D' else 'D'
                P.emit('add', other, (holder,), ('f', j), pi_fwd(j))
                P.emit('add', holder, (other,), ('f', j), pi_back(j))
                holder = other
    if fix:
        P.emit('add', 'O', (holder,), None, lambda H: H & 1)
    if drop is not None:
        del P.ops[drop]
    P.params = p
    P.cache = cache
    return P


# ---------------- verifier ----------------
def chain_value(x0, Fs):
    x = x0.copy()
    for j in range(Fs.shape[1]):
        x = Fs[np.arange(len(x)), j, x]
    return x


def items_of(x0, Fs):
    """the input items: x0 and each whole table f_j (one array object per item and batch).
    Registers are (B, S) arrays: B instances, S starting contents per instance."""
    it = {'x0': x0[:, None]}
    for j in range(1, Fs.shape[1] + 1):
        it[('f', j)] = np.ascontiguousarray(Fs[:, j - 1, :])
    return it


def run(P, R, items):
    """R: dict name -> (B, S) int64.  Each op is handed only the registers it reads and its own item."""
    for kind, t, reads, item, fn in P.ops:
        it = () if item is None else (items[item],)
        m = 2 ** P.widths[t]
        if kind == 'add':
            R[t] = (R[t] + fn(*[R[r] for r in reads], *it)) % m
        else:
            R[t] = fn(R[t], *[R[r] for r in reads], *it) % m
    return R


def check_perm_ops(P, items):
    """every 'perm' op permutes its register, for every instance in the batch"""
    seen = set()
    for kind, t, reads, item, fn in P.ops:
        if kind != 'perm' or item in seen:
            continue
        seen.add(item)
        assert reads == ()
        m = 2 ** P.widths[t]
        f = items[item]
        B = f.shape[0]
        out = fn(np.tile(np.arange(m), (B, 1)), f)
        if not (np.sort(out, axis=1) == np.arange(m)).all():
            return False
    return True


def verify(P, items, R0, x0, Fs):
    """True iff every register but O returns to its start and O gains x_n mod K, on every case."""
    K = P.params['K']
    R = run(P, {r: v.copy() for r, v in R0.items()}, items)
    ok = all((R[r] == R0[r]).all() for r in R0 if r != 'O')
    ok &= bool(((R['O'] - R0['O']) % K == (chain_value(x0, Fs) % K)[:, None]).all())
    return ok


def check_single_cycle(x0, Fs, n, k):
    """One tour step (Pi^_1 ... Pi^_n) on phase-0 codes is the Euler-tour successor T; check that T is a
    single cycle through all L darts, for every instance in the batch."""
    p = params(n, k)
    K, Np, L = p['K'], p['Np'], p['L']
    B = Fs.shape[0]
    step = np.tile(np.arange(4 * Np * K), (B, 1))
    for j in range(1, n + 1):
        step = _comp(merged_pi(np.ascontiguousarray(Fs[:, j - 1, :]), j, n, K, Np), step)
    cur = np.zeros(B, dtype=np.int64)
    seen = np.zeros((B, L), dtype=bool)
    rows = np.arange(B)
    for _ in range(L):
        if (cur & 1).any():
            return False
        if seen[rows, cur >> 1].any():
            return False
        seen[rows, cur >> 1] = True
        cur = step[rows, cur]
    return bool(seen.all() and (cur == 0).all())
