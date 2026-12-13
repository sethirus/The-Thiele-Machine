import itertools, json, sys
import numpy as np
import onebit, chainprog as cp
from verify_chains import all_inputs
rng = np.random.default_rng(99)
rows = []
def chk(k, n, mode, exhaustive, nrand=0, batch=2000):
    g = onebit.Gen(k, n, mode).build(); P = g.P
    assert len(P.ins) == onebit.count_ops(k, n, mode)
    cases = 0
    if exhaustive:
        x0, Fs = all_inputs(k, n)
        for regs in itertools.product([0, 1], repeat=P.nregs if hasattr(P, 'nregs') else len(P.widths)):
            R0 = [np.full((1, len(x0)), v, dtype=np.int64) for v in regs]
            assert onebit.verify(P, x0, Fs, R0); cases += len(x0)
    else:
        while cases < nrand:
            B = min(batch, nrand - cases)
            x0 = rng.integers(0, k, size=B); Fs = rng.integers(0, k, size=(B, n, k))
            R0 = [rng.integers(0, 2, size=(1, B)) for _ in P.widths]
            assert onebit.verify(P, x0, Fs, R0); cases += B
    c = P.counts()
    row = dict(method=P.name, k=k, n=n, reg_bits=c['reg_bits'], ops=c['ops'], erasures=0, max_reads=c['max_reads'],
               cases=cases, mode='exhaustive' if exhaustive else 'random')
    rows.append(row); print(row, flush=True)
    # negative control
    del P.ins[len(P.ins) // 2]
    x0 = rng.integers(0, k, size=4000); Fs = rng.integers(0, k, size=(4000, n, k))
    R0 = [rng.integers(0, 2, size=(1, 4000)) for _ in P.widths]
    assert not onebit.verify(P, x0, Fs, R0)

for n in (1, 2, 4, 8, 16, 32, 64, 128, 256):
    chk(2, n, 'aff', n <= 8, nrand=20000 if n <= 64 else 2000)
for n in (1, 2, 4, 8, 16, 32):
    chk(2, n, 'mat', n <= 4, nrand=10000 if n <= 16 else 2000)
for n in (1, 2, 4, 8, 16):
    chk(3, n, 'mat', n <= 2, nrand=10000 if n <= 8 else 1000)
for n in (1, 2, 4, 8):
    chk(4, n, 'mat', n <= 1, nrand=10000 if n <= 4 else 1000)
json.dump(rows, open('results_onebit.json', 'w'), indent=1)
