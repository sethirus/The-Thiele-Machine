"""Comparison table at equal register-bit budgets, from results.csv.  python3 table.py"""
import csv, os
HERE = os.path.dirname(os.path.abspath(__file__))
rows = list(csv.DictReader(open(os.path.join(HERE, 'results.csv'))))
for r in rows:
    for k in ('h', 'slots', 'reg_bits', 'ops', 'erasures', 'pc_bits'):
        r[k] = int(r[k])
    assert r['verified'] == 'True'


def alg(h, name):
    return next(r for r in rows if r['h'] == h and r['method'] == name)


def peb(h, B):
    """clean pebble plays with at most B slots: list of (erasures, ops)"""
    return sorted({(r['erasures'], r['ops']) for r in rows if r['h'] == h and r['method'].startswith('pebble clean')
                   and r['slots'] <= B})


def frontier(pts):
    out, best = [], None
    for e, t in sorted(pts):
        if best is None or t < best:
            out.append((e, t)); best = t
    return out


BUDGETS = {2: [3, 4, 5], 3: [3, 4, 5, 6], 4: [3, 5, 6, 7], 5: [3, 6, 7, 8]}
print('| h | bits B | pebbling, fastest: ops (erasures) | pebbling, fewest erasures: erasures (ops) '
      '| reversible pebbling ops | BOC ops, 0 erasures | Cook-Mertz ops, 0 erasures |')
print('|---|---|---|---|---|---|---|')
for h, Bs in BUDGETS.items():
    boc, cm = alg(h, 'BOC'), alg(h, 'CM-scaled_add')
    for B in Bs:
        f = frontier(peb(h, B))
        if f:
            fast = f'{f[-1][1]} ({f[-1][0]})'
            few = f'{f[0][0]} ({f[0][1]})'
            rev = str(f[0][1]) if f[0][0] == 0 else 'impossible'
        else:
            fast = few = rev = 'impossible'
        cmv = str(cm['ops']) if B >= cm['reg_bits'] else 'does not fit'
        print(f"| {h} | {B} | {fast} | {few} | {rev} | {boc['ops']} | {cmv} |")
print()
print('control (program counter) bits, ceil(log2(ops+1)):')
for h in range(2, 6):
    boc, cm = alg(h, 'BOC'), alg(h, 'CM-scaled_add')
    print(h, 'BOC', boc['pc_bits'], 'CM', cm['pc_bits'])
print()
print('erasure/time frontier of clean pebbling at each slot count:')
for h in range(2, 6):
    for S in sorted({r['slots'] for r in rows if r['h'] == h and r['method'].startswith('pebble clean')}):
        pts = {(r['erasures'], r['ops']) for r in rows if r['h'] == h and r['slots'] == S and r['method'].startswith('pebble clean')}
        print(h, S, ' '.join(f'{e}:{t}' for e, t in frontier(pts)))
