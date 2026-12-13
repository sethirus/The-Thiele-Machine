"""Exact search: shortest zero-erasure programs with TWO one-bit registers (T,R).
Every op is T += c0 + c1*R or R += c0 + c1*T with (c0,c1) a function of ONE input item, so for a fixed
input it is an affine bijection of GF(2)^2 (a program over AGL(2,2) ~ S4).
Tasks: (a) AND_n of n input bits (the restriction a_i=0, x0=1 of the k=2 chain, b_i = f_i(0)+f_i(1));
       (b) the full k=2 chain x_1 = f_1(x_0) (n=1).
Goal: for every input, the product equals 'T += answer' (catalytic: R restored, T gains the answer)."""
import itertools, sys
from collections import deque

def perm_of(target, c0, c1):
    p = []
    for s in range(4):
        T, R = s & 1, s >> 1
        if target == 0: T ^= c0 ^ (c1 & R)
        else: R ^= c0 ^ (c1 & T)
        p.append(T | (R << 1))
    return tuple(p)

# group closure
gens = {perm_of(t, c0, c1) for t in (0, 1) for c0 in (0, 1) for c1 in (0, 1)}
elems = [tuple(range(4))]; idx = {elems[0]: 0}
q = deque(elems)
while q:
    a = q.popleft()
    for g in gens:
        c = tuple(g[a[s]] for s in range(4))  # apply a then g
        if c not in idx:
            idx[c] = len(elems); elems.append(c); q.append(c)
G = len(elems)
mul = [[idx[tuple(elems[g][elems[a][s]] for s in range(4))] for g in range(G)] for a in range(G)]  # mul[a][g] = g after a
ID = 0
TPLUS1 = idx[perm_of(0, 1, 0)]

def search(inputs, item_of_op_value, answer, maxdepth):
    """inputs: list of input tuples; ops: list of per-input element lists; BFS on tuple states."""
    ops = item_of_op_value
    start = tuple([ID] * len(inputs))
    goal = tuple(TPLUS1 if answer(x) else ID for x in inputs)
    seen = {start}; layer = [start]
    for d in range(1, maxdepth + 1):
        nxt = []
        for st in layer:
            for op in ops:
                ns = tuple(mul[st[i]][op[i]] for i in range(len(inputs)))
                if ns not in seen:
                    if ns == goal:
                        return d, len(seen)
                    seen.add(ns); nxt.append(ns)
        layer = nxt
        print(f'  depth {d}: new {len(nxt)} total {len(seen)}', flush=True)
        if not nxt: return None, len(seen)
    return None, len(seen)

def ops_for_items(inputs, items):
    """items: list of (function input->item value, number of values). op = target + item + table value->(c0,c1)."""
    ops = set()
    for t in (0, 1):
        for fn, nv in items:
            for tab in itertools.product(range(4), repeat=nv):
                ops.add(tuple(idx[perm_of(t, tab[fn(x)] & 1, tab[fn(x)] >> 1)] for x in inputs))
    return sorted(ops)

if __name__ == '__main__':
    print('|AGL(2,2)| =', G)
    for n in range(1, int(sys.argv[1]) + 1 if len(sys.argv) > 1 else 3):
        inputs = list(itertools.product((0, 1), repeat=n))
        items = [(lambda x, i=i: x[i], 2) for i in range(n)]
        ops = ops_for_items(inputs, items)
        d, sz = search(inputs, ops, lambda x: all(x), 40)
        print(f'AND_{n}: shortest 2-register program length = {d}  (states explored {sz})', flush=True)
    # full chain n=1: inputs x0 in {0,1}, f1 table (f(0),f(1))
    inputs = [(x0, u, v) for x0 in (0, 1) for u in (0, 1) for v in (0, 1)]
    items = [(lambda x: x[0], 2), (lambda x: x[1] + 2 * x[2], 4)]
    ops = ops_for_items(inputs, items)
    d, sz = search(inputs, ops, lambda x: (x[1], x[2])[x[0]], 40)
    print(f'chain k=2 n=1: shortest 2-register program = {d} (states {sz})')
