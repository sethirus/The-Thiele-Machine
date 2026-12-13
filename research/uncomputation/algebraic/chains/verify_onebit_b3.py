import numpy as np, onebit
rng = np.random.default_rng(5)
for k, n in [(5, 1), (5, 2), (5, 4), (6, 4), (8, 1), (8, 2), (8, 4)]:
    P = onebit.Gen(k, n, 'mat').build().P
    assert len(P.ins) == onebit.count_ops(k, n, 'mat')
    B = 2000
    x0 = rng.integers(0, k, size=B); Fs = rng.integers(0, k, size=(B, n, k))
    R0 = [rng.integers(0, 2, size=(1, B)) for _ in P.widths]
    ok = onebit.verify(P, x0, Fs, R0)
    print(k, n, 'bits', sum(P.widths), 'ops', len(P.ins), 'max reads', P.counts()['max_reads'], 'ok', ok); assert ok
