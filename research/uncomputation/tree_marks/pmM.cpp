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
int main(int argc, char** argv) {
    // pmM H A B C E : least moves empty -> W (root held, |W|<=C) in room A, then W -> empty in room B
    if (argc < 6) { fprintf(stderr, "usage: pmM H A B C E\n"); return 1; }
    H = atoi(argv[1]); int A = atoi(argv[2]), Bm = atoi(argv[3]), Cc = atoi(argv[4]); E = atoi(argv[5]);
    S = std::max(A, Bm);
    N = (1 << (H + 1)) - 1;
    hgt.assign(N, 0); lc.assign(N, 0); rc.assign(N, 0); par.assign(N, -1);
    build(0, H); tables();
    u64 M = cum[S + 1];
    std::vector<uint16_t> prev(2 * M, INF), cur(2 * M, INF);
    std::vector<uint8_t> changed(2 * M, 0);
    int T = omp_get_max_threads();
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
    // relax state (phase ph, board j with given count/rootbit) to value tt; handles 0-cost phase switch
    auto relax = [&](int t, int ph, u64 j, int cnt, bool rootHeld, int tt) {
        if (amin(&cur[ph * M + j], tt)) lpush(t, ph * M + j, tt);
        if (ph == 0 && rootHeld && cnt <= Cc && cnt <= Bm) {
            if (amin(&cur[M + j], tt)) lpush(t, M + j, tt);
        }
    };
    for (int e = 0; e <= E; e++) {
        bucket.clear();
        if (e == 0) { cur[0] = 0; bucket.resize(1); bucket[0].push_back(0); }
        else {
            cur = prev;
            #pragma omp parallel
            {
                int t = omp_get_thread_num();
                std::vector<CR> v(N);
                #pragma omp for schedule(dynamic, 65536)
                for (u64 ii = 0; ii < 2 * M; ii++) {
                    if (!changed[ii]) continue;
                    int ph = ii >= M; u64 i = ii - ph * M;
                    Bd b = boardOf(i);
                    fill(b, 0, v);
                    int tt = prev[ii] + 1;
                    for (int p = 0; p < N; p++) {
                        if (hgt[p] == 0) continue;
                        if (!((b >> p) & 1)) continue;
                        if (((b >> lc[p]) & 1) && ((b >> rc[p]) & 1)) continue;
                        u64 j = flipIndex(b, p, v);
                        Bd nb = b ^ ((Bd)1 << p);
                        relax(t, ph, j, v[0].c - 1, (bool)(nb & 1), tt);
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
                    u64 ii = B0[q];
                    if (cur[ii] != d) continue;
                    int ph = ii >= M; u64 i = ii - ph * M;
                    int room = ph ? Bm : A;
                    Bd b = boardOf(i);
                    fill(b, 0, v);
                    int cnt = v[0].c;
                    if (cnt > room) continue;
                    for (int p = 0; p < N; p++) {
                        bool held = (b >> p) & 1;
                        if (hgt[p] > 0 && !(((b >> lc[p]) & 1) && ((b >> rc[p]) & 1))) continue;
                        if (!held && cnt >= room) continue;
                        u64 j = flipIndex(b, p, v);
                        Bd nb = b ^ ((Bd)1 << p);
                        relax(t, ph, j, cnt + (held ? -1 : 1), (bool)(nb & 1), d + 1);
                    }
                }
            }
            std::vector<uint32_t>().swap(bucket[d]);
            merge();
        }
        u64 nch = 0;
        #pragma omp parallel for reduction(+:nch)
        for (u64 i = 0; i < 2 * M; i++) {
            bool ch = (e == 0) ? (cur[i] != INF) : (cur[i] < prev[i]);
            changed[i] = ch; nch += ch;
        }
        int val = cur[M + 0];
        printf("e=%d M=%s\n", e, val == INF ? "-" : std::to_string(val).c_str());
        fflush(stdout);
        if (val == 2 * N - 1 + 1 || (e > 0 && nch == 0)) break;
        std::swap(prev, cur);
    }
    return 0;
}
