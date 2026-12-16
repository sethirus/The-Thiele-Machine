// Meet in the middle on permutations of the four register contents.
// Compile with g++ -std=c++17 -O3. Every key stores all input rows exactly.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using namespace std;
using Board = unsigned __int128;
using Row = array<int, 4>;
struct Hash {
    size_t operator()(Board b) const {
        uint64_t a = b, c = b >> 64;
        return (a ^ (c * 0x9e3779b97f4a7c15ULL)) * 0x94d049bb133111ebULL;
    }
};

struct Problem {
    int rows;
    int mul[24][24]{};
    vector<vector<int>> renames;
    vector<Board> gates;
    Board goal = 0;

    Problem(int bits, bool chain, bool symmetry) : rows(1 << bits) {
        vector<Row> perms;
        Row p{0,1,2,3};
        do perms.push_back(p); while (next_permutation(p.begin(), p.end()));
        auto index = [&](Row r) {
            auto i = find(perms.begin(), perms.end(), r);
            if (i == perms.end()) throw logic_error("non-permutation");
            return int(i - perms.begin());
        };
        for (int a=0; a<24; ++a) for (int b=0; b<24; ++b) {
            for (int j=0; j<4; ++j) p[j] = perms[b][perms[a][j]];
            mul[a][b] = index(p); // first a, then b
        }
        int flip = index({1,0,3,2});
        for (int x=0; x<rows; ++x) {
            // Chain row = (x0, table[0], table[1]), low bit first.
            bool hit = chain ? ((x >> (1 + (x&1))) & 1) : x == rows-1;
            if (hit) goal |= Board(flip) << (5*x);
        }
        for (int dst : {0,1}) for (int i=0; i<(chain ? 2 : bits); ++i) {
            int values = chain && i==1 ? 4 : 2;
            for (int rule=0; rule<(1<<(2*values)); ++rule) {
                Board gate = 0;
                for (int x=0; x<rows; ++x) {
                    int v = (x >> i) & (values-1);
                    for (int j=0; j<4; ++j) {
                        int other = (j >> (1-dst)) & 1;
                        int delta = (rule >> (2*v + other)) & 1;
                        p[j] = j ^ (delta << dst);
                    }
                    int g = index(p);
                    if (mul[g][g]) throw logic_error("non-involution");
                    gate |= Board(g) << (5*x);
                }
                gates.push_back(gate);
            }
        }
        sort(gates.begin(), gates.end());
        gates.erase(unique(gates.begin(), gates.end()), gates.end());
        if (chain || !symmetry) return;
        vector<int> order(bits);
        iota(order.begin(), order.end(), 0);
        while (next_permutation(order.begin(), order.end())) {
            vector<int> src(rows);
            for (int x=0; x<rows; ++x)
                for (int j=0; j<bits; ++j)
                    src[x] |= ((x >> j)&1) << order[j];
            // Each renaming must preserve both the goal and the full alphabet.
            if (rename(goal,src) != goal) throw logic_error("goal changed");
            for (auto g : gates)
                if (!binary_search(gates.begin(),gates.end(),rename(g,src)))
                    throw logic_error("gate set changed");
            renames.push_back(src);
        }
    }
    static int get(Board a, int i) { return (a >> (5*i)) & 31; }
    Board then(Board a, Board b) const {
        Board r = 0;
        for (int i=0; i<rows; ++i) r |= Board(mul[get(a,i)][get(b,i)]) << (5*i);
        return r;
    }
    Board rename(Board a, const vector<int>& src) const {
        Board r = 0;
        for (int i=0; i<rows; ++i) r |= Board(get(a,src[i])) << (5*i);
        return r;
    }
    Board canonical(Board a) const {
        Board best = a;
        for (const auto& src : renames) {
            for (int j=rows-1; j>=0; --j) {
                int u = get(a,src[j]), v = get(best,j);
                if (u < v) best = rename(a,src);
                if (u != v) break;
            }
        }
        return best;
    }

    int solve(int radius) const {
        unordered_map<Board,int,Hash> distance{{0,0}};
        vector<Board> layer{0};
        for (int d=1; d<=radius; ++d) {
            vector<Board> next;
            for (auto a : layer) for (auto g : gates) {
                auto u = canonical(then(a,g));
                if (distance.emplace(u,d).second) next.push_back(u);
            }
            layer.swap(next);
        }
        // A path starting at the goal applies the very same generators.
        // The orbit relation commutes with left multiplication by goal.
        int best = 2*radius+1;
        for (auto [u,d] : distance) {
            auto it = distance.find(canonical(then(goal,u)));
            if (it != distance.end()) best = min(best,d+it->second);
        }
        cout << rows << ' ' << gates.size() << ' ' << distance.size() << ' ';
        return best;
    }
};

int main() {
    cout << Problem(3,true,false).solve(2) << '\n';
    for (int n=1; n<=4; ++n) {
        int limit = n==4 ? 5 : 1<<(n-1);
        int d = Problem(n,false,true).solve(limit);
        if (d > 2*limit) cout << ">" << 2*limit;
        else cout << d;
        cout << '\n' << flush;
        if (n<4) {
            int full = Problem(n,false,false).solve(limit);
            cout << full << '\n' << flush;
            if (full != d) return 1;
        }
    }
}
