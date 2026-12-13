"""Verify the Euler-tour chain programs of logspace.py (see logspace.md).

exhaustive: every x0 in [k], every n-tuple of tables [k] -> [k], and every starting content of the
            catalytic registers (D, C, O; in the strict set U starts at 0) -- or, where marked 'clean+',
            every instance from the zero start plus every start for a random sample of instances.
random:     random instances and random starting contents for longer chains and wider values.
negative:   deliberately broken programs must be rejected.
"""
import itertools, json, sys, time
import numpy as np
import logspace as ls

rng = np.random.default_rng(20261213)
results = []
CHUNK = 1 << 21          # instance-times-start cases per batch


def pad(Fs, k, K):
    if K > k:
        ext = np.broadcast_to(np.arange(k, K), Fs.shape[:2] + (K - k,))
        Fs = np.concatenate([Fs, ext], axis=2)
    return Fs


def all_instances(n, k):
    tabs = np.array(list(itertools.product(range(k), repeat=k)), dtype=np.int64)
    idx = np.array(list(itertools.product(range(len(tabs)), repeat=n)), dtype=np.int64).reshape(-1, n)
    Fs = tabs[idx]
    x0 = np.repeat(np.arange(k), len(Fs))
    Fs = np.tile(Fs, (k, 1, 1))
    return x0, Fs


def all_starts(P):
    names = [r for r in P.widths if r != 'U']
    grids = np.meshgrid(*[np.arange(2 ** P.widths[r]) for r in names], indexing='ij')
    st = {r: g.ravel() for r, g in zip(names, grids)}
    S = len(st[names[0]])
    if 'U' in P.widths:
        st['U'] = np.zeros(S, dtype=np.int64)
    return st, S


def run_cases(P, x0, Fs, starts, S):
    """x0 (B,), Fs (B,n,K) padded, starts: dict r -> (S,) contents applied to every instance."""
    B = len(x0)
    per = max(1, CHUNK // S)
    for a in range(0, B, per):
        xb, Fb = x0[a:a + per], Fs[a:a + per]
        items = ls.items_of(xb, Fb)
        R0 = {r: np.broadcast_to(v[None, :], (len(xb), S)).copy() for r, v in starts.items()}
        if not ls.verify(P, items, R0, xb, Fb):
            return False
        if any(o[0] == 'perm' for o in P.ops) and not ls.check_perm_ops(P, items):
            return False
        if S > 1 and not ls.check_single_cycle(xb, Fb, Fb.shape[1], P.params['k']):
            return False
    return True


def run_random(P, k, n, B, S, clean_U=True):
    K = P.params['K']
    x0 = rng.integers(0, k, size=B)
    Fs = pad(rng.integers(0, k, size=(B, n, k)), k, K)
    items = ls.items_of(x0, Fs)
    R0 = {r: rng.integers(0, 2 ** w, size=(B, S)) for r, w in P.widths.items()}
    if 'U' in R0 and clean_U:
        R0['U'][:] = 0
    ok = ls.verify(P, items, R0, x0, Fs)
    if any(o[0] == 'perm' for o in P.ops):
        ok &= ls.check_perm_ops(P, items)
    return ok, B * S


def record(P, k, n, ok, cases, mode, secs):
    c = P.counts()
    p = P.params
    row = dict(model=P.name.split()[1], n=n, k=k, b=p['b'], room_bits=c['room_bits'],
               widths=dict(P.widths), ops=c['ops'], erasures=c['erasures'], perm_ops=c['perm_ops'],
               max_reg_reads=c['max_reads'], pc_bits=c['pc_bits'], tour_steps=p['L'],
               verified=bool(ok), cases=int(cases), mode=mode, secs=round(secs, 1))
    results.append(row)
    print(row, flush=True)
    assert ok, row


def exhaustive(model, n, k, sample=None):
    t0 = time.time()
    P = ls.gen(n, k, model)
    K = P.params['K']
    x0, Fs = all_instances(n, k)
    Fs = pad(Fs, k, K)
    starts, S = all_starts(P)
    if sample is None:
        ok = run_cases(P, x0, Fs, starts, S)
        cases, mode = len(x0) * S, 'exhaustive'
    else:
        zero = {r: np.zeros(1, dtype=np.int64) for r in P.widths}
        ok = run_cases(P, x0, Fs, zero, 1)
        pick = rng.choice(len(x0), size=min(sample, len(x0)), replace=False)
        ok &= run_cases(P, x0[pick], Fs[pick], starts, S)
        cases, mode = len(x0) + len(pick) * S, f'clean+ (all {len(x0)} instances from zero; all {S} starts on {len(pick)})'
    record(P, k, n, ok, cases, mode, time.time() - t0)


def random_check(model, n, k, B, S):
    t0 = time.time()
    P = ls.gen(n, k, model)
    ok, cases = run_random(P, k, n, B, S)
    record(P, k, n, ok, cases, 'random', time.time() - t0)


def negatives():
    out = []
    def expect_fail(desc, P, k, n, clean_U=True, clean_all=False):
        if clean_all:
            K = P.params['K']
            x0, Fs = all_instances(n, k)
            Fs = pad(Fs, k, K)
            zero = {r: np.zeros(1, dtype=np.int64) for r in P.widths}
            ok = run_cases(P, x0, Fs, zero, 1)
        else:
            ok, _ = run_random(P, k, n, 400, 16, clean_U=clean_U)
        print('negative control:', desc, '->', 'rejected' if not ok else 'NOT REJECTED', flush=True)
        out.append(dict(control=desc, rejected=not ok))
        assert not ok
    n, k = 3, 4
    L = ls.params(n, k)['L']
    for model in ('general', 'strict'):
        P = ls.gen(n, k, model)
        for frac in (0.1, 0.5, 0.9):
            Q = ls.gen(n, k, model, drop=int(len(P.ops) * frac))
            expect_fail(f'{model}: delete operation {int(len(P.ops) * frac)} of {len(P.ops)}', Q, k, n)
        expect_fail(f'{model}: walk L-1 = {L - 1} steps instead of L', ls.gen(n, k, model, steps=L - 1), k, n)
        expect_fail(f'{model}: omit the final phase correction', ls.gen(n, k, model, fix=False), k, n)
        expect_fail(f'{model}: counter one bit wider (not mod K)', ls.gen(n, k, model, cwidth=3), k, n)
    expect_fail('strict: temporary U starts dirty', ls.gen(n, k, 'strict'), k, n, clean_U=False)
    expect_fail('general: walk half the tour (L/2 steps), clean start, all instances',
                ls.gen(2, 3, 'general', steps=ls.params(2, 3)['L'] // 2), 3, 2, clean_all=True)
    # a 'perm' operation that is not a bijection must be caught by the bijectivity check
    P = ls.gen(2, 3, 'general')
    i = next(i for i, o in enumerate(P.ops) if o[0] == 'perm')
    kind, t, reads, item, fn = P.ops[i]
    P.ops[i] = (kind, t, reads, item, lambda Dv, f, fn=fn: fn(Dv, f) & ~1)     # drops the phase bit
    x0, Fs = all_instances(2, 3)
    items = ls.items_of(x0[:50], pad(Fs, 3, 4)[:50])
    ok = ls.check_perm_ops(P, items)
    print('negative control: perm operation made non-injective ->', 'rejected' if not ok else 'NOT REJECTED')
    out.append(dict(control='perm operation made non-injective', rejected=not ok))
    assert not ok
    # an addition whose target is among its reads is refused when the program is built
    try:
        ls.Program([('A', 2)], 'x').emit('add', 'A', ('A',), None, lambda a: a)
        refused = False
    except AssertionError:
        refused = True
    print('negative control: addition reading its own target ->', 'refused' if refused else 'NOT REFUSED')
    out.append(dict(control='addition reading its own target', rejected=refused))
    assert refused
    # a clean start never uses the phase correction: omitting it is invisible from zero (a sanity check)
    P = ls.gen(2, 3, 'general', fix=False)
    x0, Fs = all_instances(2, 3)
    ok = run_cases(P, x0, pad(Fs, 3, 4), {r: np.zeros(1, dtype=np.int64) for r in P.widths}, 1)
    print('sanity: without the phase correction the clean start still works:', ok)
    assert ok
    return out


if __name__ == '__main__':
    which = sys.argv[1:] or ['exhaustive', 'random', 'neg']
    neg = []
    if 'exhaustive' in which:
        for n in range(1, 9):
            exhaustive('general', n, 2)
        for n in range(1, 8):
            exhaustive('strict', n, 2)
        for n in (1, 2, 3):
            exhaustive('general', n, 3)
            exhaustive('strict', n, 3)
        for n in (1, 2):
            exhaustive('general', n, 4)
            exhaustive('strict', n, 4)
        exhaustive('general', 1, 5)
        exhaustive('strict', 1, 5)
        exhaustive('general', 1, 6, sample=200)
        exhaustive('strict', 1, 6, sample=100)
    if 'random' in which:
        for model in ('general', 'strict'):
            for n, k in [(8, 2), (16, 2), (31, 2), (64, 2), (8, 4), (16, 4), (8, 6), (15, 8), (32, 8),
                         (8, 16), (16, 16), (40, 13), (64, 16), (8, 32), (100, 3), (128, 4), (256, 2), (20, 100)]:
                size = n * k
                B, S = (500, 16) if size <= 256 else ((64, 8) if size <= 1024 else (8, 4))
                random_check(model, n, k, B=B, S=S)
    if 'neg' in which:
        neg = negatives()
    tag = '_'.join(which)
    json.dump(dict(results=results, negative_controls=neg), open(f'results_logspace_{tag}.json', 'w'), indent=1)
