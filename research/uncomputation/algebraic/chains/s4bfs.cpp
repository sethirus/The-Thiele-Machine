// BFS over programs over a group: state = tuple of group elements (one per input), 5 bits each, <= 12 inputs.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <unordered_set>
using namespace std;
int main(int argc, char** argv) {
    FILE* f = fopen(argv[1], "r"); int maxd = atoi(argv[2]);
    int G, NI, NO; fscanf(f, "%d %d %d", &G, &NI, &NO);
    vector<vector<int>> mul(G, vector<int>(G));
    for (auto& r : mul) for (auto& x : r) fscanf(f, "%d", &x);
    vector<int> goal(NI); for (auto& x : goal) fscanf(f, "%d", &x);
    vector<vector<int>> ops(NO, vector<int>(NI));
    for (auto& o : ops) for (auto& x : o) fscanf(f, "%d", &x);
    auto pack = [&](const vector<int>& v) { uint64_t s = 0; for (int i = 0; i < NI; i++) s |= (uint64_t)v[i] << (5 * i); return s; };
    uint64_t start = 0, g = pack(goal);
    unordered_set<uint64_t> seen; seen.reserve(1 << 26); seen.insert(start);
    vector<uint64_t> layer{start};
    for (int d = 1; d <= maxd; d++) {
        vector<uint64_t> nxt;
        for (uint64_t st : layer) {
            for (auto& o : ops) {
                uint64_t ns = 0;
                for (int i = 0; i < NI; i++) { int a = (st >> (5 * i)) & 31; ns |= (uint64_t)mul[a][o[i]] << (5 * i); }
                if (seen.insert(ns).second) {
                    if (ns == g) { printf("FOUND depth %d (states %zu)\n", d, seen.size()); return 0; }
                    nxt.push_back(ns);
                }
            }
        }
        printf("depth %d new %zu total %zu\n", d, nxt.size(), seen.size()); fflush(stdout);
        if (nxt.empty()) { printf("exhausted: goal unreachable\n"); return 0; }
        layer.swap(nxt);
    }
    printf("not found up to depth %d\n", maxd);
}
