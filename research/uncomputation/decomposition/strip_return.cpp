// The strip part of the tree return in ../decomposition.md, section 5 (item T1).
// Strip squares 1..N above a glued input (on the tree: the foot, with every side input held).
// Out: p pennies and at most one mark, ending with the placement of N while N-1 is held.
// Back: after N is committed away and one more slot is freed, p + 1 pennies and no mark must
// clear the board X that was left, i.e. X must be reachable from empty with p + 1 pennies for free.
//
//   strip_return p N        prints "ok", the out play (squares toggled, the last one N) and a
//                           free play from empty to X with p + 1 pennies; "none" if no X exists
//   strip_return p lo hi    prints the number of usable boards X for each N in lo..hi
#include <cstdio>
#include <charconv>
#include <cstring>
#include <cstdint>
#include <vector>
#include <deque>
#include <unordered_map>
typedef uint64_t u64;
struct Res { std::unordered_map<u64, int> d; std::unordered_map<u64, std::pair<u64, int>> par; };
static Res search(int S, int n, int Mmax) {   // 0-1 BFS on boards over squares 1..n, at most S pennies
    Res R; std::deque<u64> q; R.d[0] = 0; q.push_back(0);
    while (!q.empty()) {
        u64 b = q.front(); q.pop_front(); int c = R.d[b], cnt = __builtin_popcountll(b);
        for (int v = 1; v <= n; v++) {
            u64 bit = 1ULL << (v - 1); bool have = v == 1 || ((b >> (v - 2)) & 1);
            u64 nb; int w;
            if (b & bit) { nb = b ^ bit; w = have ? 0 : 1; }
            else { if (!have || cnt >= S) continue; nb = b | bit; w = 0; }
            if (c + w > Mmax) continue;
            auto it = R.d.find(nb);
            if (it == R.d.end() || it->second > c + w) {
                R.d[nb] = c + w; R.par[nb] = {b, v};
                if (w) q.push_back(nb); else q.push_front(nb);
            }
        }
    }
    return R;
}
static std::vector<int> path(Res& R, u64 b) {
    std::vector<int> p;
    while (b) { auto pr = R.par[b]; p.push_back(pr.second); b = pr.first; }
    return std::vector<int>(p.rbegin(), p.rend());
}
static int usable(int p, int N, u64* ex, Res* out, Res* back) {
    Res R = search(p, N - 1, 1), F = search(p + 1, N - 1, 0);
    int k = 0;
    for (auto& [x, c] : R.d) {
        if (!((x >> (N - 2)) & 1) || __builtin_popcountll(x) >= p) continue;   // N-1 held, a spare
        if (F.d.count(x)) { if (!k && ex) *ex = x; k++; }
    }
    if (out) *out = R; if (back) *back = F;
    return k;
}
static bool bounded(const char* arg, int lo, int hi, int& value) {
    const char* end = arg + std::strlen(arg);
    auto result = std::from_chars(arg, end, value);
    return result.ec == std::errc{} && result.ptr == end && value >= lo && value <= hi;
}
int main(int argc, char** argv) {
    int p, lo, hi;
    // Only the N - 1 positions below the target occupy bits of a board.
    if ((argc != 3 && argc != 4) || !bounded(argv[1], 1, 64, p) ||
        !bounded(argv[2], 2, 65, lo) || (argc == 4 && !bounded(argv[3], lo, 65, hi))) {
        std::fprintf(stderr, "Expected 1 <= p <= 64 and 2 <= N (or lo <= hi) <= 65\n");
        return 2;
    }
    if (argc == 3) {
        int N = lo; u64 x = 0; Res R, F;
        if (!usable(p, N, &x, &R, &F)) { printf("none\n"); return 1; }
        printf("ok\n");
        for (int v : path(R, x)) printf("%d ", v); printf("%d\n", N);
        for (int v : path(F, x)) printf("%d ", v); printf("\n");
        return 0;
    }
    for (int N = lo; N <= hi; N++) printf("N=%d usable boards %d\n", N, usable(p, N, 0, 0, 0));
    return 0;
}
