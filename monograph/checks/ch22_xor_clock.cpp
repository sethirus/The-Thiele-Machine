// The mixing game of ch22_xor_search.cpp, searched against the clock.
// Nothing in the test suite runs this file.
//
// A board is the span V of what the S registers hold.  A query at k (allowed
// when k = 1 or answer k-1 is held whole) may replace V by any board V' with
// V + <e_k> = V' + <e_k> that still holds answer k-1 whole; that is one tick.
// Adding one register into another changes no board, so it costs nothing
// here: this is the count most generous to the machine.  A mark drops V to
// any hyperplane of it and is one tick.
//
// For each number of marks it prints, for answers 1, 2, 3, ..., the fewest
// ticks after which that answer is held whole (-1 if never).  With a fifth
// argument only penny boards are kept, which is the penny game.
//
//   g++ -O2 -std=c++17 -o ch22_xor_clock ch22_xor_clock.cpp
//   ./ch22_xor_clock 3 24 5 200          registers, answers, marks, most ticks
//   ./ch22_xor_clock 3 24 5 200 pennies
//   ./ch22_xor_clock 4 15 0 200
//
// Found, with no marks: two registers 1 2 4, the pennies' ticks; three
// registers 1 2 3 5 7 9 12 where pennies take 1 2 3 5 7 9 13; four registers
// 1 2 3 4 6 8 10 12 14 16 19 22 26 30 35 where pennies take
// 1 2 3 4 6 8 10 12 14 16 20 24 28 32 38.  With marks, for two registers and
// up to four marks and three registers and up to five: the same ticks as
// pennies up to the wall at Turing's pace, S(S+1)/2 + (S-1)M, where both take
// 2N - S; never fewer than 2N - S; with three registers one tick fewer than
// pennies on the last answer pennies reach; and the answers past it that
// pennies never reach.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned __int128 key_t128;
typedef uint32_t u32;
struct KeyHash { size_t operator()(key_t128 k) const { return std::hash<unsigned long long>()((unsigned long long)(k ^ (k >> 64)) * 0x9E3779B97F4A7C15ULL); } };
static int n, S;
struct Board { u32 b[4]; int d; };
static inline int top(u32 v) { return 31 - __builtin_clz(v); }
static u32 reduce_by(const Board& V, u32 v) { for (int i = 0; i < V.d; i++) if (v >> top(V.b[i]) & 1) v ^= V.b[i]; return v; }
static void add(Board& V, u32 v) {
  v = reduce_by(V, v); if (!v) return; int p = top(v);
  for (int i = 0; i < V.d; i++) if (V.b[i] >> p & 1) V.b[i] ^= v;
  int i = V.d++; V.b[i] = v; while (i > 0 && V.b[i - 1] < V.b[i]) { swap(V.b[i - 1], V.b[i]); i--; }
}
static key_t128 pack(const Board& V) { key_t128 k = 0; for (int i = 0; i < V.d; i++) k = (k << 30) | V.b[i]; return (k << 3) | V.d; }
static Board unpack(key_t128 k) { Board V; V.d = (int)(k & 7); k >>= 3; for (int i = V.d - 1; i >= 0; i--) { V.b[i] = (u32)(k & 0x3fffffff); k >>= 30; } return V; }
static Board hyperplane(const Board& V, int f, u32& u) {
  int p = __builtin_ctz(f); u = V.b[p]; Board W; W.d = 0;
  for (int i = 0; i < V.d; i++) { if (i == p) continue; add(W, (f >> i & 1) ? (V.b[i] ^ V.b[p]) : V.b[i]); }
  return W;
}
static bool allwhole(const Board& V) { for (int i = 0; i < V.d; i++) if (V.b[i] & (V.b[i] - 1)) return false; return true; }
int main(int argc, char** argv) {
  S = atoi(argv[1]); n = atoi(argv[2]); int marks = atoi(argv[3]); int maxt = atoi(argv[4]);
  bool pennies = argc > 5;
  vector<unordered_set<key_t128, KeyHash>> seen(marks + 1);
  vector<vector<int>> best(marks + 1, vector<int>(n + 1, -1));
  vector<pair<key_t128,int>> layer, next;
  Board empty; empty.d = 0; seen[0].insert(pack(empty)); layer.push_back({pack(empty), 0});
  for (int t = 0; t <= maxt && !layer.empty(); t++) {
    next.clear();
    for (auto& st : layer) {
      Board V = unpack(st.first); int m = st.second;
      for (int k = 1; k <= n; k++) if (best[m][k] < 0 && reduce_by(V, 1u << (k - 1)) == 0) best[m][k] = t;
      auto push = [&](Board& W, int mm) {
        if (W.d > S) return; if (pennies && !allwhole(W)) return;
        key_t128 kk = pack(W); if (seen[mm].insert(kk).second) next.push_back({kk, mm});
      };
      for (int k = 1; k <= n; k++) {
        u32 ek = 1u << (k - 1); int c = 0;
        if (k > 1) { u32 prev = 1u << (k - 2); if (reduce_by(V, prev) != 0) continue; for (int i = 0; i < V.d; i++) if (prev >> top(V.b[i]) & 1) c |= 1 << i; }
        if (V.d <= S - 1) for (int a = 0; a < (1 << V.d); a++) { u32 u = 0; for (int i = 0; i < V.d; i++) if (a >> i & 1) u ^= V.b[i]; Board W = V; add(W, u ^ ek); push(W, m); }
        for (int f = 1; f < (1 << V.d); f++) { if (k > 1 && (__builtin_popcount(f & c) & 1)) continue; u32 u; Board W = hyperplane(V, f, u); add(W, u ^ ek); push(W, m); }
      }
      if (m < marks) for (int f = 1; f < (1 << V.d); f++) { u32 u; Board W = hyperplane(V, f, u); push(W, m + 1); }
    }
    layer.swap(next);
  }
  for (int m = 0; m <= marks; m++) {
    printf("%s S=%d M<=%d:", pennies ? "pennies" : "mixing ", S, m);
    for (int k = 1; k <= n; k++) { int b = -1; for (int j = 0; j <= m; j++) if (best[j][k] >= 0 && (b < 0 || best[j][k] < b)) b = best[j][k]; printf(" %d", b); }
    printf("\n");
  }
  size_t tot = 0; for (auto& s : seen) tot += s.size(); fprintf(stderr, "boards %zu\n", tot);
  return 0;
}
