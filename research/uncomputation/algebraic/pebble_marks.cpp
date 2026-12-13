// Exact least-move pebble plays on a complete binary tree with S slots and at most E marks.
//
//   pebble_marks H S E [clean|reach] [play]
//
// Moves (one tick each): place/lift a leaf (free); place/lift an internal node while
// both children are held (free, reversible); lift a held internal node while a child is
// missing ("paid lift", costs one mark = one erasure).  A placement needs a free slot.
// Goal clean: the root is the only pebble.  Goal reach: the root is held.
// BFS over (board class, marks spent) where boards are identified up to swapping the
// two children of any node (this preserves legality, cost and marks, and fixes start
// and goals).  Prints, for every e<=E, the least ticks with at most e marks.
// With "play", prints one witness play per e as preorder node indices (lifted to
// numbered boards), one line per e:  e ticks : moves...  (paid lifts prefixed with '-').
// Preorder layout: node at bit p with subtree height k has children p+1 and p+2^k.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <unordered_map>
#include <vector>
#include <algorithm>

typedef uint64_t B;
static int H, S, E, N;
static std::vector<int> hgt, lc, rc;

static void build(int p, int k) {
    hgt[p] = k;
    if (k == 0) { lc[p] = rc[p] = -1; return; }
    lc[p] = p + 1; rc[p] = p + (1 << k);
    build(lc[p], k - 1); build(rc[p], k - 1);
}
static B canon(B b, int p, int k) {  // returns canonical block of subtree at p (bits relative to p)
    B self = (b >> p) & 1;
    if (k == 0) return self;
    int w = (1 << k) - 1;
    B L = canon(b, p + 1, k - 1), R = canon(b, p + (1 << k), k - 1);
    if (L > R) std::swap(L, R);
    return self | (L << 1) | (R << (w + 1));
}
static inline B C(B b) { return canon(b, 0, H); }

struct Info { B parent; int pe; };

int main(int argc, char** argv) {
    if (argc < 4) { fprintf(stderr, "usage\n"); return 1; }
    H = atoi(argv[1]); S = atoi(argv[2]); E = atoi(argv[3]);
    bool clean = !(argc > 4 && std::string(argv[4]) == "reach");
    bool play = argc > 5 && std::string(argv[5]) == "play";
    N = (1 << (H + 1)) - 1;
    if (N > 63 || E > 40) { fprintf(stderr, "too big\n"); return 1; }
    hgt.assign(N, 0); lc.assign(N, 0); rc.assign(N, 0);
    build(0, H);
    // visited: per e, map canonical board -> parent (canonical board, parent e)
    std::vector<std::unordered_map<B, Info>> vis(E + 1);
    std::vector<std::pair<B, int>> cur, nxt;
    vis[0][0] = {0, -1};
    cur.push_back({0, 0});
    std::vector<int> best(E + 1, -1);
    std::vector<B> goalBoard(E + 1, 0); std::vector<int> goalE(E + 1, 0);
    int found = 0, t = 0;
    B rootOnly = 1;  // bit 0
    while (!cur.empty() && found <= E) {
        // check goals in current layer
        for (auto& s : cur) {
            bool g = clean ? (s.first == rootOnly) : (s.first & 1);
            if (g) for (int e = s.second; e <= E; e++) if (best[e] < 0) { best[e] = t; goalBoard[e] = s.first; goalE[e] = s.second; found++; }
        }
        // for "at most e" bookkeeping: best[e] set from first arrival with marks<=e (done above)
        bool all = true; for (int e = 0; e <= E; e++) if (best[e] < 0) all = false;
        if (all) break;
        nxt.clear();
        for (auto& s : cur) {
            B b = s.first; int e = s.second; int cnt = __builtin_popcountll(b);
            for (int p = 0; p < N; p++) {
                bool held = (b >> p) & 1;
                int w = 0;
                if (hgt[p] > 0) {
                    bool kids = ((b >> lc[p]) & 1) && ((b >> rc[p]) & 1);
                    if (!kids) { if (!held) continue; w = 1; }
                }
                if (!held && cnt >= S) continue;
                if (e + w > E) continue;
                B nb = C(b ^ (B(1) << p));
                int ne = e + w;
                // skip if dominated: reached already with <= ne marks
                bool seen = false;
                for (int f = 0; f <= ne; f++) if (vis[f].count(nb)) { seen = true; break; }
                if (seen) continue;
                vis[ne][nb] = {b, e};
                nxt.push_back({nb, ne});
            }
        }
        std::swap(cur, nxt);
        t++;
    }
    size_t tot = 0; for (auto& m : vis) tot += m.size();
    printf("H=%d S=%d E=%d goal=%s states=%zu\n", H, S, E, clean ? "clean" : "reach", tot);
    for (int e = 0; e <= E; e++) printf("marks<=%d: %s\n", e, best[e] < 0 ? "impossible" : std::to_string(best[e]).c_str());
    if (!play) return 0;
    for (int e = 0; e <= E; e++) {
        if (best[e] < 0) continue;
        // recover chain of canonical states; find marks at goal
        B g = goalBoard[e]; int ge = goalE[e];
        std::vector<std::pair<B, int>> chain;
        B b = g; int f = ge;
        while (true) {
            chain.push_back({b, f});
            Info in = vis[f][b];
            if (in.pe < 0) break;
            b = in.parent; f = in.pe;
        }
        std::reverse(chain.begin(), chain.end());
        // lift to numbered play
        B real = 0; std::string out; int used = 0;
        for (size_t i = 1; i < chain.size(); i++) {
            B target = chain[i].first; int dm = chain[i].second - chain[i - 1].second;
            int cnt = __builtin_popcountll(real); bool ok = false;
            for (int p = 0; p < N && !ok; p++) {
                bool held = (real >> p) & 1; int w = 0;
                if (hgt[p] > 0) {
                    bool kids = ((real >> lc[p]) & 1) && ((real >> rc[p]) & 1);
                    if (!kids) { if (!held) continue; w = 1; }
                }
                if (!held && cnt >= S) continue;
                if (w != dm) continue;
                B nb = real ^ (B(1) << p);
                if (C(nb) == target) {
                    real = nb; ok = true; used += w;
                    out += (w ? " -" : " ") + std::to_string(p);
                }
            }
            if (!ok) { fprintf(stderr, "lift failed\n"); return 2; }
        }
        printf("play e=%d ticks=%zu marks=%d :%s\n", e, chain.size() - 1, used, out.c_str());
    }
    return 0;
}
