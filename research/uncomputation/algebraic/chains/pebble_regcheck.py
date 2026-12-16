"""Run exact (BFS) strip plays as register programs on random chain instances: checks that a reach/clean
play with S slots of b bits computes x_n, and counts wipes (each erases b bits)."""
import numpy as np, itertools
import strip, chainprog as cp
rng = np.random.default_rng(7)
rows = []
for k in (2, 3, 4):
    b = max(1, int(np.ceil(np.log2(k))))
    for (N, S, M, clean) in [(3, 2, 0, False), (5, 2, 2, False), (2, 2, 0, True), (6, 2, 4, True), (7, 3, 0, False),
                             (4, 3, 0, True), (11, 3, 2, False), (8, 3, 2, True), (15, 4, 0, False), (8, 4, 0, True),
                             (16, 4, 0, False), (16, 4, 1, True), (13, 4, 1, True)]:
        res = strip.bfs(N, S, M, clean=clean, want_play=True)
        if res is None:
            rows.append((k, N, S, M, clean, 'infeasible')); continue
        T, moves = res
        P = cp.gen_pebble(moves, S, b, k)
        B = 3000
        x0 = rng.integers(0, k, size=B); Fs = rng.integers(0, k, size=(B, N, k))
        R = [np.zeros((b, B), dtype=np.int64) for _ in range(S)]
        cp.run_with_wipes(P, R, x0, Fs)
        x = cp.truth(x0, Fs)
        s = P.final_slot[N]
        val = sum(R[s][t] << t for t in range(b))
        ok = np.array_equal(val, x)
        if clean:
            ok &= all(not np.any(R[i]) for i in range(S) if i != s)
        first = sum(j == 1 and kind != 'wipe' for j, kind in moves)
        assert len(P.ins) == T + (4*(k-1)-1)*first
        assert ok and T == (strip.price_clean if clean else strip.price_reach)(N, S, M)
        rows.append((k, N, S, M, clean, T, len(P.ins), P.wipes, P.wipes * b, S * b, ok))
for r in rows: print(r)
