// Exact search on the strip 1..n for the settle-and-forget job of ../decomposition.md.
// Rules (as settle.py): a board is a set of held squares, at most S of them.
//   place v : v not held, v-1 held (or v = 1 and the input available), a free slot
//   lift v  : v held, v-1 held (or v = 1 and the input available)          free
//   wipe v  : v held, v-1 not held (v >= 2, or v = 1 with the input gone)   one mark
//   commit  : n held, record open; move form: n leaves the board           free here
// With 'room' the input is square 0: it starts held, takes one of the S slots, can
// never be placed again, and lifting it is always a wipe (one mark).
// Goal: record kept and board empty.  The commit is the toll and is not counted.
//
//   strip_search marks S n room|glued   least marks at unlimited time (0-1 BFS)
//   strip_search time  S n Mmax         least ticks with at most M marks, M = 0..Mmax,
//                                       glued input, move form (plain BFS on
//                                       (board, record, marks))
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <deque>
#include <string>
typedef uint64_t u64;
static int S, n, NB;            // NB = number of bit positions
static u64 C[70][70];
static std::vector<u64> off;    // off[k] = number of boards with fewer than k pennies
static inline u64 rnk(u64 b) {
    int k = __builtin_popcountll(b);
    u64 r = off[k]; int i = 0;
    while (b) { int p = __builtin_ctzll(b); b &= b - 1; i++; r += C[p][i]; }
    return r;
}
int main(int argc, char** argv) {
    if (argc < 5) { fprintf(stderr, "usage: strip_search marks S n room|glued | time S n Mmax\n"); return 1; }
    std::string mode = argv[1]; S = atoi(argv[2]); n = atoi(argv[3]);
    for (int i = 0; i < 70; i++) { C[i][0] = 1; for (int j = 1; j <= i; j++) C[i][j] = C[i-1][j-1] + (j <= i - 1 ? C[i-1][j] : 0); }
    if (mode == "marks") {
        bool room = std::string(argv[4]) == "room";
        int sh = room ? 1 : 0; NB = n + sh;
        off.assign(S + 2, 0);
        for (int k = 0; k <= S; k++) off[k + 1] = off[k] + C[NB][k];
        u64 tot = off[S + 1];
        std::vector<uint8_t> dist(2 * tot, 255);
        std::deque<std::pair<u64, int>> dq;
        u64 st = room ? 1 : 0;
        dist[2 * rnk(st)] = 0; dq.push_back({st, 0});
        u64 tb = 1ULL << (n - 1 + sh);
        int ans = -1;
        while (!dq.empty()) {
            auto [b, r] = dq.front(); dq.pop_front();
            int d = dist[2 * rnk(b) + r];
            if (r == 1 && b == 0) { ans = d; break; }
            int cnt = __builtin_popcountll(b);
            auto push = [&](u64 nb, int nr, int w) {
                u64 id = 2 * rnk(nb) + nr;
                if (dist[id] > d + w) { dist[id] = d + w; if (w) dq.push_back({nb, nr}); else dq.push_front({nb, nr}); }
            };
            if (room && (b & 1)) push(b ^ 1, r, 1);
            for (int v = 1; v <= n; v++) {
                u64 bit = 1ULL << (v - 1 + sh);
                bool have = (v == 1) ? (room ? (b & 1) : true) : ((b >> (v - 2 + sh)) & 1);
                if (b & bit) push(b ^ bit, r, have ? 0 : 1);
                else if (have && cnt < S) push(b | bit, r, 0);
            }
            if (r == 0 && (b & tb)) push(b ^ tb, 1, 0);
        }
        printf("%d\n", ans);
        return 0;
    }
    if (mode == "time") {
        int Mmax = atoi(argv[4]); NB = n;
        off.assign(S + 2, 0);
        for (int k = 0; k <= S; k++) off[k + 1] = off[k] + C[NB][k];
        u64 tot = off[S + 1];
        int L = Mmax + 1;
        std::vector<uint16_t> dist(2 * L * tot, 65535);
        std::vector<int> best(L, -1);
        std::vector<std::tuple<u64, int, int>> cur, nxt;
        dist[0] = 0; cur.push_back({0, 0, 0});
        u64 tb = 1ULL << (n - 1);
        int d = 0;
        while (!cur.empty()) {
            nxt.clear();
            for (auto [b, r, m] : cur) {
                if (r == 1 && b == 0 && best[m] < 0) best[m] = d;
                int cnt = __builtin_popcountll(b);
                auto push = [&](u64 nb, int nr, int nm) {
                    u64 id = (rnk(nb) * 2 + nr) * L + nm;
                    if (dist[id] == 65535) { dist[id] = d + 1; nxt.push_back({nb, nr, nm}); }
                };
                for (int v = 1; v <= n; v++) {
                    u64 bit = 1ULL << (v - 1);
                    bool have = (v == 1) ? true : ((b >> (v - 2)) & 1);
                    if (b & bit) { if (have) push(b ^ bit, r, m); else if (m < Mmax) push(b ^ bit, r, m + 1); }
                    else if (have && cnt < S) push(b | bit, r, m);
                }
                if (r == 0 && (b & tb)) push(b ^ tb, 1, m);
            }
            std::swap(cur, nxt); d++;
        }
        // least ticks with at most M marks
        int run = -1;
        for (int m = 0; m < L; m++) {
            if (best[m] >= 0 && (run < 0 || best[m] < run)) run = best[m];
            printf("%d%c", run, m + 1 < L ? ' ' : '\n');
        }
        return 0;
    }
    return 1;
}
