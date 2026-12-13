// meet-in-the-middle shortest program over a group (ops are involutions here: T += c0 + c1 R).
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
typedef unsigned __int128 u128;
struct H { size_t operator()(u128 x) const { return std::hash<uint64_t>()((uint64_t)x ^ (uint64_t)(x >> 64) * 0x9E3779B97F4A7C15ULL); } };
#include <unordered_map>
#include <unordered_set>
using namespace std;
int G, NI, NO; vector<vector<int>> mul, ops;
u128 applyop(u128 st, const vector<int>& o) {
    u128 ns = 0;
    for (int i = 0; i < NI; i++) { int a = (st >> (5 * i)) & 31; ns |= ((u128)mul[a][o[i]]) << (5 * i); }
    return ns;
}
int main(int argc, char** argv) {
    FILE* f = fopen(argv[1], "r"); int DF = atoi(argv[2]), DB = atoi(argv[3]);
    if (fscanf(f, "%d %d %d", &G, &NI, &NO) != 3) return 1;
    mul.assign(G, vector<int>(G)); for (auto& r : mul) for (auto& x : r) if (fscanf(f, "%d", &x) != 1) return 1;
    vector<int> goal(NI); for (auto& x : goal) if (fscanf(f, "%d", &x) != 1) return 1;
    ops.assign(NO, vector<int>(NI)); for (auto& o : ops) for (auto& x : o) if (fscanf(f, "%d", &x) != 1) return 1;
    // check involutions
    for (auto& o : ops) for (int i = 0; i < NI; i++) if (mul[o[i]][o[i]] != 0) { printf("non-involution op\n"); return 1; }
    u128 g = 0; for (int i = 0; i < NI; i++) g |= (u128)goal[i] << (5 * i);
    unordered_map<u128, int, H> fw; fw.reserve(1 << 24); fw[0] = 0;
    vector<u128> layer{0};
    for (int d = 1; d <= DF; d++) {
        vector<u128> nxt;
        for (auto st : layer) for (auto& o : ops) { u128 ns = applyop(st, o); if (fw.emplace(ns, d).second) nxt.push_back(ns); }
        layer.swap(nxt); fprintf(stderr, "fw depth %d: %zu\n", d, layer.size());
    }
    int best = 1 << 30;
    unordered_set<u128, H> bw; bw.reserve(1 << 24); bw.insert(g);
    if (fw.count(g)) best = fw[g];
    vector<u128> bl{g};
    for (int d = 1; d <= DB; d++) {
        vector<u128> nxt;
        for (auto st : bl) for (auto& o : ops) {
            u128 ns = applyop(st, o);
            if (d == DB) { auto it = fw.find(ns); if (it != fw.end() && it->second + d < best) best = it->second + d; continue; }
            if (bw.insert(ns).second) {
                nxt.push_back(ns);
                auto it = fw.find(ns); if (it != fw.end() && it->second + d < best) best = it->second + d;
            }
        }
        bl.swap(nxt); fprintf(stderr, "bw depth %d: %zu  best so far %d\n", d, bl.size(), best);
    }
    if (best <= DF + DB) printf("shortest length = %d\n", best); else printf("no program of length <= %d\n", DF + DB);
}
