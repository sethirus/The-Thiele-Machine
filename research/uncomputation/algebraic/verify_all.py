"""Build, verify and count every program; write results.csv.  Run:  python3 verify_all.py
Needs ./pebble_marks (g++ -O2 -o pebble_marks pebble_marks.cpp)."""
import itertools, subprocess, os, sys, csv
import numpy as np
import regprog as rp
import control

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'out')
os.makedirs(OUT, exist_ok=True)
rng = np.random.default_rng(20261213)
rows = []


def all_instances(tree):
    nl, ni = tree.first_leaf, tree.first_leaf - 1
    L = np.array(list(itertools.product([0, 1], repeat=nl)), dtype=np.int8)
    F = np.array(list(itertools.product(range(16), repeat=ni)), dtype=np.int64)
    bits = ((F[..., None] >> np.arange(4)) & 1).astype(np.int8)          # (nF, ni, 4)
    leaves = np.repeat(L, len(F), axis=0)
    tables = np.zeros((len(L) * len(F), tree.N + 1, 4), dtype=np.int8)
    tables[:, 1:tree.first_leaf, :] = np.tile(bits, (len(L), 1, 1))
    return leaves, tables


def check_catalytic(P, tree, exhaustive, nrand):
    """returns (ok, number of (instance, initial register) cases tested)"""
    q = P.field
    if exhaustive:
        leaves, tables = all_instances(tree)
        n = 0
        for tau in itertools.product(range(q), repeat=P.nregs):
            R0 = np.array(tau, dtype=np.int8)[:, None].repeat(len(leaves), axis=1)
            if not rp.verify(P, tree, leaves, tables, R0):
                return False, n
            n += len(leaves)
        return True, n
    n = 0
    for _ in range(nrand // 20000 or 1):
        b = min(20000, nrand)
        leaves, tables = rp.random_instances(tree, b, rng)
        R0 = rng.integers(0, q, size=(P.nregs, b), dtype=np.int8)
        if not rp.verify(P, tree, leaves, tables, R0):
            return False, n
        n += b
    return True, n


# ---------------- algebraic programs ----------------
NRAND = {3: 200000, 4: 60000, 5: 20000}
for h in range(1, 6):
    tree = rp.Tree(h)
    for P in (rp.gen_boc(tree), rp.gen_cm(tree, 'scaled_add'), rp.gen_cm(tree, 'lemma14')):
        ok, n = check_catalytic(P, tree, h <= 2, NRAND.get(h, 0))
        c = P.counts()
        alg = 'BOC' if P.name == 'BOC' else 'CM'
        ctl = control.run(h, alg, 'natural')
        assert len(ctl['emitted']) == sum(1 for i in P.instrs if i[0] == 'add'), 'control machine mismatch'
        rows.append(dict(h=h, method=P.name, slots=P.nregs, reg_bits=c['reg_bits'], marks_allowed='-',
                         ops=c['ops'], erasures=c['irreversible'], erased_bits=c['erased_bits'],
                         pc_bits=c['pc_bits'], frame_assignments=ctl['assignments'],
                         frame_values_overwritten=str(ctl['overwritten']).replace(',', ';'),
                         registers_start='arbitrary (catalytic)', verified=ok,
                         cases=('exhaustive ' if h <= 2 else 'random ') + str(n)))
        print(rows[-1], flush=True)
        assert ok

# negative controls: the verifier must reject broken programs
tree = rp.Tree(3)
P = rp.gen_boc(tree); del P.instrs[5]
L_, T_ = rp.random_instances(tree, 2000, rng)
assert not rp.verify(P, tree, L_, T_, rng.integers(0, 2, size=(3, 2000), dtype=np.int8))
P = rp.gen_cm(tree); P.instrs = P.instrs[:-1]
assert not rp.verify(P, tree, L_, T_, rng.integers(0, 4, size=(3, 2000), dtype=np.int8))
print('negative controls rejected: ok')


# ---------------- pebbling programs ----------------
def plays(h, S, E, goal):
    fn = os.path.join(OUT, f'play_h{h}_S{S}_E{E}_{goal}.txt')
    if not os.path.exists(fn):
        res = subprocess.run([os.path.join(HERE, 'pebble_marks'), str(h), str(S), str(E), goal, 'play'],
                             capture_output=True, text=True, check=True)
        open(fn, 'w').write(res.stdout)
    txt = open(fn).read().splitlines()
    best = {}
    for ln in txt:
        if ln.startswith('marks<='):
            e, v = ln[7:].split(': ')
            best[int(e)] = None if v == 'impossible' else int(v)
    pl = {int(ln.split()[1][2:]): ln for ln in txt if ln.startswith('play')}
    return best, pl


def check_clean(P, tree, exhaustive, nrand, copy_out):
    if exhaustive:
        leaves, tables = rp.all_instances(tree) if hasattr(rp, 'all_instances') else all_instances(tree)
    else:
        leaves, tables = rp.random_instances(tree, nrand, rng)
    R0 = np.zeros((P.nregs, len(leaves)), dtype=np.int8)
    if copy_out:
        R0[P.out_reg] = rng.integers(0, 2, size=len(leaves), dtype=np.int8)
    return rp.verify(P, tree, leaves, tables, R0, out_reg=P.out_reg), len(leaves)


CLEAN = [(1, 3, 2), (2, 4, 6), (2, 5, 6), (3, 5, 14), (3, 6, 14), (3, 7, 14),
         (4, 6, 14), (4, 7, 14), (4, 8, 14), (5, 7, 24), (5, 8, 16)]
REACH = [(1, 3), (2, 4), (3, 5), (3, 6), (4, 6), (4, 7), (5, 8)]
for h, S, E in CLEAN:
    tree = rp.Tree(h)
    best, pl = plays(h, S, E, 'clean')
    prev = None
    for e in range(E + 1):
        if best[e] is None or best[e] == prev:
            continue
        prev = best[e]
        moves = rp.parse_play(pl[e], h)
        P = rp.gen_pebble(tree, moves, S)
        assert P.peak <= S and len(P.instrs) == best[e]
        ok, n = check_clean(P, tree, h <= 2, 20000, False)
        c = P.counts()
        rows.append(dict(h=h, method='pebble clean' + (' reversible' if c['irreversible'] == 0 else ' with marks'),
                         slots=S, reg_bits=S, marks_allowed=e, ops=c['ops'], erasures=c['irreversible'],
                         erased_bits=c['erased_bits'], pc_bits=c['pc_bits'], frame_assignments='-',
                         frame_values_overwritten='-', registers_start='zero (clean)', verified=ok,
                         cases=('exhaustive ' if h <= 2 else 'random ') + str(n)))
        print(rows[-1], flush=True)
        assert ok
for h, S in REACH:
    tree = rp.Tree(h)
    best, pl = plays(h, S, 0, 'reach')
    if best[0] is None:
        continue
    P = rp.gen_pebble(tree, rp.parse_play(pl[0], h), S, copy_out=True)
    ok, n = check_clean(P, tree, h <= 2, 20000, True)
    c = P.counts()
    rows.append(dict(h=h, method='pebble reach+copy+reverse (Bennett)', slots=S + 1, reg_bits=S + 1, marks_allowed=0,
                     ops=c['ops'], erasures=c['irreversible'], erased_bits=0, pc_bits=c['pc_bits'],
                     frame_assignments='-', frame_values_overwritten='-',
                     registers_start='zero work; output arbitrary', verified=ok,
                     cases=('exhaustive ' if h <= 2 else 'random ') + str(n)))
    print(rows[-1], flush=True)
    assert ok

with open(os.path.join(HERE, 'results.csv'), 'w', newline='') as f:
    w = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
    w.writeheader()
    w.writerows(rows)
print('wrote results.csv with', len(rows), 'rows')
