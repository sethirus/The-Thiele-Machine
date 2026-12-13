import itertools, sys, time, json
import numpy as np
import chainprog as cp

rng = np.random.default_rng(20261213)
results = []

def all_inputs(k, n):
    """every (x0, f_1..f_n) — returns x0 (B,), Fs (B,n,k)"""
    tabs = np.array(list(itertools.product(range(k), repeat=k)), dtype=np.int64)  # k^k tables
    nt = len(tabs)
    idx = np.array(list(itertools.product(range(nt), repeat=n)), dtype=np.int64).reshape(-1, n)
    Fs = tabs[idx]                       # (nt^n, n, k)
    x0 = np.repeat(np.arange(k), len(Fs))
    Fs = np.tile(Fs, (k, 1, 1))
    return x0, Fs

def rand_inputs(k, n, B):
    return rng.integers(0, k, size=B), rng.integers(0, k, size=(B, n, k))

def reg_shapes(P):
    if 'CM/GF(4)' in P.name:
        return [('gf4', 1)] * len(P.widths)
    return [('bits', w) for w in P.widths]

def rand_regs(P, B):
    return [rng.integers(0, 4, size=(1, B)) if kind == 'gf4' else rng.integers(0, 2, size=(w, B))
            for kind, w in reg_shapes(P)]

def all_reg_contents(P):
    sh = reg_shapes(P)
    choices = [range(4) if kind == 'gf4' else range(2 ** w) for kind, w in sh]
    for combo in itertools.product(*choices):
        yield [np.array([[c]]) if kind == 'gf4' else np.array([[(c >> t) & 1] for t in range(w)])
               for c, (kind, w) in zip(combo, sh)]

def check(P, k, n, rep=None, exhaustive=False, nrand=0, batch=4000, pad4=False):
    t0 = time.time(); cases = 0
    if exhaustive:
        x0, Fs = all_inputs(k, n)
        if pad4: Fs = np.concatenate([Fs, np.zeros(Fs.shape[:2] + (4 - k,), dtype=np.int64)], axis=2)
        for regs in all_reg_contents(P):
            R0 = [np.repeat(r, len(x0), axis=1) for r in regs]
            if not cp.verify(P, x0, Fs, R0, rep):
                return False, cases, 'exhaustive'
            cases += len(x0)
        mode = 'exhaustive'
    else:
        done = 0
        while done < nrand:
            B = min(batch, nrand - done)
            x0, Fs = rand_inputs(k, n, B)
            if pad4: Fs = np.concatenate([Fs, rng.integers(0, 4, size=Fs.shape[:2] + (4 - k,))], axis=2)
            R0 = rand_regs(P, B)
            if not cp.verify(P, x0, Fs, R0, rep):
                return False, cases, 'random'
            done += B; cases += B
        mode = 'random'
    return True, cases, mode

def record(P, k, n, ok, cases, mode):
    c = P.counts()
    row = dict(method=P.name, k=k, n=n, regs=c['regs'], reg_bits=c['reg_bits'], ops=c['ops'],
               erasures=c['erasures'], bit_updates=c['bit_updates'], max_reg_reads=c['max_reads'],
               verified=ok, cases=cases, mode=mode)
    results.append(row); print(row, flush=True)
    assert ok

if __name__ == '__main__':
    which = sys.argv[1:] or ['tree2', 'treeM', 'direct', 'neg']
    if 'tree2' in which:
        rep = cp.Affine2()
        for top in ('linear', 'constleaf'):
            for j in range(1, 9):
                n = 2 ** j
                P = cp.gen_tree(rep, n, top)
                if n <= 4:
                    ok, cases, mode = check(P, 2, n, rep, exhaustive=True)
                elif n == 8:
                    ok, cases, mode = check(P, 2, n, rep, exhaustive=True)
                else:
                    ok, cases, mode = check(P, 2, n, rep, nrand=20000 if n <= 64 else 4000, batch=4000)
                record(P, 2, n, ok, cases, mode)
    if 'treeM' in which:
        for k in (2, 3, 4):
            rep = cp.Matrix(k)
            for j in range(1, 9 if k < 4 else 8):
                n = 2 ** j
                P = cp.gen_tree(rep, n, 'linear')
                if k == 2 and n == 2:
                    ok, cases, mode = check(P, k, n, rep, exhaustive=True)
                else:
                    ok, cases, mode = check(P, k, n, rep, nrand=20000 if n <= 32 else 2000, batch=2000)
                record(P, k, n, ok, cases, mode)
    if 'direct' in which:
        for n in range(1, 15):
            P = cp.gen_direct_k2(n)
            if n <= 8:
                ok, cases, mode = check(P, 2, n, exhaustive=True)
            else:
                ok, cases, mode = check(P, 2, n, nrand=20000 if n <= 12 else 2000, batch=2000)
            record(P, 2, n, ok, cases, mode)
        for n in range(1, 9):
            P = cp.gen_direct_k3_cm(n)
            if n <= 2:
                ok, cases, mode = check(P, 3, n, exhaustive=True)
            else:
                ok, cases, mode = check(P, 3, n, nrand=20000 if n <= 6 else 2000, batch=2000)
            record(P, 3, n, ok, cases, mode)
        for k in (3, 4):
            for n in range(1, 8 if k == 4 else 7):
                P = cp.gen_direct_b2(n)
                if n == 1:
                    ok, cases, mode = check(P, k, n, exhaustive=True, pad4=(k == 3))
                else:
                    ok, cases, mode = check(P, k, n, nrand=20000 if n <= 5 else 2000, batch=2000, pad4=(k == 3))
                record(P, k, n, ok, cases, mode)
    if 'neg' in which:
        # negative controls: deleting one instruction must be detected
        rep = cp.Affine2()
        for P in (cp.gen_tree(rep, 8, 'linear'), cp.gen_tree(cp.Matrix(3), 8, 'linear'), cp.gen_direct_k2(6),
                  cp.gen_direct_k3_cm(4), cp.gen_direct_b2(4)):
            k = 3 if ('k=3' in P.name) else (4 if 'b=2' in P.name else 2)
            del P.ins[len(P.ins) // 3]
            ok, _, _ = check(P, k, int(P.name and 8 if 'tree' in P.name else (6 if 'k=2' in P.name else 4)),
                             rep if 'Affine' in P.name else (cp.Matrix(3) if 'Matrix' in P.name else None),
                             nrand=2000, pad4=('b=2' in P.name))
            print('negative control', P.name, 'rejected' if not ok else 'NOT REJECTED'); assert not ok
        # wrong identity: compact (non-bilinear) composition must fail -> shown by matrix vs naive product check
    json.dump(results, open('results_' + '_'.join(which) + '.json', 'w'), indent=1)
