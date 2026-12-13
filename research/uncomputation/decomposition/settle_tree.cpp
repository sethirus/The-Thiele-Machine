// Layered exact search: for every e = 0..E, d_e(board) = least ticks from empty to board
// using at most e marks, boards up to child swaps, at most S pennies, complete binary tree
// of height H (H <= 6).  Rule (same as pebble_marks.cpp and the book): a leaf is placed or
// lifted freely; an internal node is placed or lifted freely while both children are held;
// a held internal node may be lifted with a child missing for one mark.  Placement needs a
// free slot.  Prints for each e: reach (first time root held) and clean (root alone).
//   pm2 H S E
// Boards are ranked exactly (canonical form: children ordered by (count, rank)).
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <cmath>
#include <string>
#include <algorithm>
#include <omp.h>
typedef unsigned __int128 Bd;
typedef uint64_t u64;
static int H, S, E, N;
static std::vector<int> hgt, lc, rc, par;
static std::vector<std::vector<u64>> n;  // n[k][c]
// off[k][c][s][a]
static std::vector<std::vector<std::vector<std::vector<u64>>>> off;
static std::vector<u64> cum;  // cum[c] for height H

static void build(int p, int k) {
    hgt[p] = k;
    if (k == 0) { lc[p] = rc[p] = -1; return; }
    lc[p] = p + 1; rc[p] = p + (1 << k);
    par[lc[p]] = p; par[rc[p]] = p;
    build(lc[p], k - 1); build(rc[p], k - 1);
}
static void tables() {
    n.assign(H + 1, std::vector<u64>(S + 1, 0));
    off.assign(H + 1, {});
    n[0][0] = 1; if (S >= 1) n[0][1] = 1;
    for (int k = 1; k <= H; k++) {
        off[k].assign(S + 1, std::vector<std::vector<u64>>(2));
        for (int c = 0; c <= S; c++) {
            u64 tot = 0;
            for (int s = 0; s < 2; s++) {
                int rem = c - s;
                off[k][c][s].assign(std::max(rem / 2 + 2, 1), 0);
                if (rem < 0) continue;
                for (int a = 0; a <= rem / 2; a++) {
                    int b = rem - a;
                    off[k][c][s][a] = tot;
                    u64 sz = (a < b) ? n[k - 1][a] * n[k - 1][b] : n[k - 1][a] * (n[k - 1][a] + 1) / 2;
                    tot += sz;
                }
                off[k][c][s][rem / 2 + 1] = tot;
            }
            n[k][c] = tot;
        }
    }
    cum.assign(S + 2, 0);
    for (int c = 0; c <= S; c++) cum[c + 1] = cum[c] + n[H][c];
}
// per-node (count, rank) of the current board
struct CR { int c; u64 r; };
static inline CR combine(int k, int s, CR L, CR R) {
    if (L.c > R.c || (L.c == R.c && L.r > R.r)) std::swap(L, R);
    int a = L.c, b = R.c, c = s + a + b;
    u64 base = off[k][c][s][a];
    u64 w = (a < b) ? L.r * n[k - 1][b] + R.r : R.r * (R.r + 1) / 2 + L.r;
    return {c, base + w};
}
static CR fill(const Bd& b, int p, std::vector<CR>& v) {
    int s = (int)((b >> p) & 1);
    if (hgt[p] == 0) { v[p] = {s, 0}; return v[p]; }
    CR L = fill(b, lc[p], v), R = fill(b, rc[p], v);
    v[p] = combine(hgt[p], s, L, R);
    return v[p];
}
// index of board b with bit p flipped, given v for b
static inline u64 flipIndex(const Bd& b, int p, const std::vector<CR>& v) {
    int s = 1 - (int)((b >> p) & 1);
    CR cur;
    if (hgt[p] == 0) cur = {s, 0};
    else cur = combine(hgt[p], s, v[lc[p]], v[rc[p]]);
    int q = p;
    while (q != 0) {
        int pp = par[q];
        int sib = (lc[pp] == q) ? rc[pp] : lc[pp];
        int sp = (int)((b >> pp) & 1);
        cur = combine(hgt[pp], sp, cur, v[sib]);
        q = pp;
    }
    if (cur.c > S) return ~0ull;
    return cum[cur.c] + cur.r;
}
static void unrank(int p, int k, int c, u64 r, Bd& b) {
    if (k == 0) { if (c) b |= (Bd)1 << p; return; }
    int s = (c >= 1 && r >= off[k][c][0][c / 2 + 1]) ? 1 : 0;
    if (s) b |= (Bd)1 << p;
    int rem = c - s;
    int a = 0;
    while (a + 1 <= rem / 2 && off[k][c][s][a + 1] <= r) a++;
    int bb = rem - a;
    u64 w = r - off[k][c][s][a];
    u64 rL, rR;
    if (a < bb) { rL = w / n[k - 1][bb]; rR = w % n[k - 1][bb]; }
    else {
        u64 x = (u64)((std::sqrt(8.0L * (long double)w + 1) - 1) / 2);
        while (x * (x + 1) / 2 > w) x--;
        while ((x + 1) * (x + 2) / 2 <= w) x++;
        rR = x; rL = w - x * (x + 1) / 2;
    }
    unrank(lc[p], k - 1, a, rL, b);
    unrank(rc[p], k - 1, bb, rR, b);
}
static Bd boardOf(u64 idx) {
    int c = 0; while (cum[c + 1] <= idx) c++;
    Bd b = 0; unrank(0, H, c, idx - cum[c], b); return b;
}
static const uint16_t INF = 65535;


static inline bool amin(uint16_t* a, uint16_t val) {
    uint16_t o = __atomic_load_n(a, __ATOMIC_RELAXED);
    while (o > val) {
        if (__atomic_compare_exchange_n(a, &o, val, true, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) return true;
    }
    return false;
}
// ---------------------------------------------------------------------------
// settle_tree: the settle-and-forget game on the complete binary tree.
//   settle_tree H S E
// Two layered searches over boards up to child swaps, for e = 0..E:
//   F[e][B] = least ticks from the empty board to B with at most e paid lifts
//             (a held inner node lifted while a child is missing);
//   G[e][B] = least ticks from the empty board to B with at most e paid drops
//             (an inner node placed while a child is missing).
// Free moves are their own inverses and a paid drop is the reverse of a paid
// lift, so G[e][B] is also the least ticks from B back to the empty board
// with at most e paid lifts.
// Settle (move commit): reach a board B with both root children held, root
// not held, |B| <= S-1; place the root; commit (the record takes it); return
// from B to empty.  An optimal play can be put in this form (../decomposition.md, Lemma
// 2), so
//   settle_e = min over B and e1+e2 <= e of F[e1][B] + 2 + G[e2][B].
// Copy commit takes one tick more with the same marks (Lemma 2).
// Prints, for each e: reach_e (root first held), clean_e (root alone),
// settle_e (move), and the split (e1,e2) attaining it.
// Base code (ranking, moves): pm4.cpp of ../tree_marks.
// ---------------------------------------------------------------------------
static void layered(std::vector<std::vector<uint16_t>>& D, bool drop) {
    u64 M = cum[S + 1];
    int T = omp_get_max_threads();
    std::vector<uint8_t> changed(M, 0);
    std::vector<std::vector<uint32_t>> bucket;
    std::vector<std::vector<std::vector<uint32_t>>> loc(T);
    auto merge = [&]() {
        for (int t = 0; t < T; t++) {
            auto& L = loc[t];
            if (bucket.size() < L.size()) bucket.resize(L.size());
            for (size_t d = 0; d < L.size(); d++) {
                bucket[d].insert(bucket[d].end(), L[d].begin(), L[d].end());
                std::vector<uint32_t>().swap(L[d]);
            }
        }
    };
    auto lpush = [&](int t, u64 i, int d) { auto& L = loc[t]; if ((int)L.size() <= d) L.resize(d + 1); L[d].push_back((uint32_t)i); };
    for (int e = 0; e <= E; e++) {
        std::vector<uint16_t>& cur = D[e];
        bucket.clear();
        if (e == 0) { cur.assign(M, INF); cur[0] = 0; bucket.resize(1); bucket[0].push_back(0); }
        else {
            const std::vector<uint16_t>& prev = D[e - 1];
            cur = prev;
            #pragma omp parallel
            {
                int t = omp_get_thread_num();
                std::vector<CR> v(N);
                #pragma omp for schedule(dynamic, 65536)
                for (u64 i = 0; i < M; i++) {
                    if (!changed[i]) continue;
                    Bd b = boardOf(i);
                    fill(b, 0, v);
                    int cnt = v[0].c;
                    int tt = prev[i] + 1;
                    for (int p = 0; p < N; p++) {
                        if (hgt[p] == 0) continue;
                        bool held = (b >> p) & 1;
                        if (((b >> lc[p]) & 1) && ((b >> rc[p]) & 1)) continue;   // both children: free move
                        if (!drop && !held) continue;
                        if (drop && (held || cnt >= S)) continue;
                        u64 j = flipIndex(b, p, v);
                        if (j == ~0ull) continue;
                        if (amin(&cur[j], tt)) lpush(t, j, tt);
                    }
                }
            }
            merge();
        }
        for (size_t d = 0; d < bucket.size(); d++) {
            std::vector<uint32_t>& B0 = bucket[d];
            #pragma omp parallel
            {
                int t = omp_get_thread_num();
                std::vector<CR> v(N);
                #pragma omp for schedule(dynamic, 4096)
                for (size_t q = 0; q < B0.size(); q++) {
                    u64 i = B0[q];
                    if (cur[i] != d) continue;
                    Bd b = boardOf(i);
                    fill(b, 0, v);
                    int cnt = v[0].c;
                    for (int p = 0; p < N; p++) {
                        bool held = (b >> p) & 1;
                        if (hgt[p] > 0 && !(((b >> lc[p]) & 1) && ((b >> rc[p]) & 1))) continue;
                        if (!held && cnt >= S) continue;
                        u64 j = flipIndex(b, p, v);
                        if (j == ~0ull) continue;
                        if (amin(&cur[j], d + 1)) lpush(t, j, d + 1);
                    }
                }
            }
            std::vector<uint32_t>().swap(bucket[d]);
            merge();
        }
        u64 nch = 0;
        #pragma omp parallel for reduction(+:nch)
        for (u64 i = 0; i < M; i++) {
            bool ch = (e == 0) ? (cur[i] != INF) : (cur[i] < D[e - 1][i]);
            changed[i] = ch; nch += ch;
        }
    }
}

int main(int argc, char** argv) {
    if (argc < 4) { fprintf(stderr, "usage: settle_tree H S E\n"); return 1; }
    H = atoi(argv[1]); S = atoi(argv[2]); E = atoi(argv[3]);
    N = (1 << (H + 1)) - 1;
    hgt.assign(N, 0); lc.assign(N, 0); rc.assign(N, 0); par.assign(N, -1);
    build(0, H); tables();
    u64 M = cum[S + 1];
    fprintf(stderr, "H=%d S=%d boards=%llu\n", H, S, (unsigned long long)M);
    std::vector<std::vector<uint16_t>> F(E + 1), G(E + 1);
    layered(F, false);
    layered(G, true);
    Bd root = 1;
    std::vector<CR> vr(N); fill(root, 0, vr);
    u64 rootIdx = cum[1] + vr[0].r;
    // per board: reach (root held), settle candidates
    std::vector<int> reach(E + 1, INF), settle(E + 1, INF), s1(E + 1, -1), s2(E + 1, -1);
    #pragma omp parallel
    {
        std::vector<int> lr(E + 1, INF), ls(E + 1, INF), l1(E + 1, -1), l2(E + 1, -1);
        #pragma omp for schedule(dynamic, 65536)
        for (u64 i = 0; i < M; i++) {
            Bd b = boardOf(i);
            int c = 0; while (cum[c + 1] <= i) c++;
            if (b & 1) { for (int e = 0; e <= E; e++) if (F[e][i] < lr[e]) lr[e] = F[e][i]; continue; }
            if (!(((b >> lc[0]) & 1) && ((b >> rc[0]) & 1))) continue;
            if (c > S - 1) continue;
            for (int e1 = 0; e1 <= E; e1++) {
                if (F[e1][i] == INF) continue;
                for (int e2 = 0; e1 + e2 <= E; e2++) {
                    if (G[e2][i] == INF) continue;
                    int tt = F[e1][i] + 2 + G[e2][i];
                    int e = e1 + e2;
                    if (tt < ls[e]) { ls[e] = tt; l1[e] = e1; l2[e] = e2; }
                }
            }
        }
        #pragma omp critical
        for (int e = 0; e <= E; e++) {
            if (lr[e] < reach[e]) reach[e] = lr[e];
            if (ls[e] < settle[e]) { settle[e] = ls[e]; s1[e] = l1[e]; s2[e] = l2[e]; }
        }
    }
    int br = INF, bs = INF, b1 = -1, b2 = -1;
    for (int e = 0; e <= E; e++) {
        if (reach[e] < br) br = reach[e];
        if (settle[e] < bs) { bs = settle[e]; b1 = s1[e]; b2 = s2[e]; }
        int cl = F[e][rootIdx];
        printf("e=%d reach=%s clean=%s settle_move=%s split=%d+%d\n", e,
               br == INF ? "-" : std::to_string(br).c_str(),
               cl == INF ? "-" : std::to_string(cl).c_str(),
               bs == INF ? "-" : std::to_string(bs).c_str(), b1, b2);
    }
    return 0;
}
