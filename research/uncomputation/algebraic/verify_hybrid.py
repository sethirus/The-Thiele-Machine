"""Hybrid zero-erasure programs: BOC on top k levels + Bennett pebbling subtrees in W clean slots.
python3 verify_hybrid.py  (appends rows to results_hybrid.csv)"""
import os, subprocess, csv
import numpy as np
import regprog as rp
HERE = os.path.dirname(os.path.abspath(__file__))
rng = np.random.default_rng(7)
rows = []
for h, k, W in [(3, 2, 3), (4, 3, 3), (4, 2, 4), (5, 4, 3), (5, 3, 4), (5, 2, 5), (5, 1, 6)]:
    hs = h - k
    res = subprocess.run([os.path.join(HERE, 'pebble_marks'), str(hs), str(W), '0', 'reach', 'play'],
                         capture_output=True, text=True, check=True).stdout
    line = [l for l in res.splitlines() if l.startswith('play')][0]
    mp = rp.preorder_to_heap(hs)
    moves = [(mp[int(t)], False) for t in line.split(':', 1)[1].split()]
    tree = rp.Tree(h)
    P = rp.gen_hybrid(tree, k, W, moves)
    ok = True; n = 0
    for _ in range(3):
        L, T = rp.random_instances(tree, 20000, rng)
        R0 = np.zeros((P.nregs, 20000), dtype=np.int8)
        R0[:3] = rng.integers(0, 2, size=(3, 20000), dtype=np.int8)   # catalytic part arbitrary, pebble part clean
        ok &= rp.verify(P, tree, L, T, R0); n += 20000
    c = P.counts()
    rows.append(dict(h=h, k=k, W=W, reg_bits=3 + W, ops=c['ops'], erasures=c['irreversible'],
                     pc_bits=c['pc_bits'], verified=ok, cases=f'random {n}'))
    print(rows[-1]); assert ok
with open(os.path.join(HERE, 'results_hybrid.csv'), 'w', newline='') as f:
    w = csv.DictWriter(f, fieldnames=list(rows[0])); w.writeheader(); w.writerows(rows)
