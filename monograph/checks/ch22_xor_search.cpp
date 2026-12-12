// The search behind ch22_xor.py, written to go further than Python can in
// the time the tests allow.  Nothing in the test suite runs this file.
//
// The game is chapter twenty-two's penny game on a chain, with one move added:
// a register may hold two or more answers mixed (their bitwise sum).  A board
// is the span V of what the S registers hold, a subspace of F_2^n, where
// coordinate k stands for answer k.  From a board:
//
//   query at k   allowed when k = 1 or answer k-1 is held whole (e_{k-1} in V).
//                The registers may first be added into one another any way
//                that can be undone; then answer k is added into any register
//                other than the one holding answer k-1.
//   mark         throw away one register's worth: drop to any hyperplane of V.
//
// For each number of marks it prints the farthest k with answer k held whole.
//
//   g++ -O2 -std=c++17 -o ch22_xor_search ch22_xor_search.cpp
//   ./ch22_xor_search 2 20 6     registers, squares on the strip, marks
//   ./ch22_xor_search 3 24 5
//   ./ch22_xor_search 4 30 1     about ten minutes and several gigabytes
//
// Found: 3, 5, 6, 7, 8, 9, 10 for two registers with 0 to 6 marks; 7, 11, 13,
// 15, 17, 19 for three with 0 to 5; 15 and 23 for four with 0 and 1.  That is
// the penny game's wall with no marks, and the penny game's wall for one more
// mark than was paid once any mark is paid.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned __int128 key_t128;
typedef uint32_t u32;
struct KeyHash {
  size_t operator()(key_t128 k) const {
    return std::hash<unsigned long long>()((unsigned long long)(k ^ (k >> 64)) * 0x9E3779B97F4A7C15ULL);
  }
};
static int n, S;
struct Board { u32 b[4]; int d; };  // a reduced basis, largest leading bit first
static inline int top(u32 v) { return 31 - __builtin_clz(v); }
static u32 reduce_by(const Board& V, u32 v) {
  for (int i = 0; i < V.d; i++) if (v >> top(V.b[i]) & 1) v ^= V.b[i];
  return v;
}
static void add(Board& V, u32 v) {
  v = reduce_by(V, v);
  if (!v) return;
  int p = top(v);
  for (int i = 0; i < V.d; i++) if (V.b[i] >> p & 1) V.b[i] ^= v;
  int i = V.d++;
  V.b[i] = v;
  while (i > 0 && V.b[i - 1] < V.b[i]) { swap(V.b[i - 1], V.b[i]); i--; }
}
static key_t128 pack(const Board& V) {
  key_t128 k = 0;
  for (int i = 0; i < V.d; i++) k = (k << 30) | V.b[i];
  return (k << 3) | V.d;
}
static Board unpack(key_t128 k) {
  Board V; V.d = (int)(k & 7); k >>= 3;
  for (int i = V.d - 1; i >= 0; i--) { V.b[i] = (u32)(k & 0x3fffffff); k >>= 30; }
  return V;
}
// The hyperplane of V cut out by f (a set of basis vectors, as bits); u is a vector of V outside it.
static Board hyperplane(const Board& V, int f, u32& u) {
  int p = __builtin_ctz(f);
  u = V.b[p];
  Board W; W.d = 0;
  for (int i = 0; i < V.d; i++) {
    if (i == p) continue;
    add(W, (f >> i & 1) ? (V.b[i] ^ V.b[p]) : V.b[i]);
  }
  return W;
}
int main(int argc, char** argv) {
  if (argc < 4) { fprintf(stderr, "usage: %s registers squares marks\n", argv[0]); return 2; }
  S = atoi(argv[1]); n = atoi(argv[2]); int marks = atoi(argv[3]);
  if (S < 1 || S > 4 || n < 1 || n > 30) { fprintf(stderr, "registers 1 to 4, squares 1 to 30\n"); return 2; }
  unordered_set<key_t128, KeyHash> seen;
  vector<key_t128> level;
  Board empty; empty.d = 0;
  seen.insert(pack(empty)); level.push_back(pack(empty));
  int far = 0;
  for (int m = 0; m <= marks; m++) {
    vector<key_t128> queue = level;
    size_t head = 0;
    while (head < queue.size()) {
      Board V = unpack(queue[head++]);
      for (int k = 1; k <= n; k++) if (reduce_by(V, 1u << (k - 1)) == 0) far = max(far, k);
      for (int k = 1; k <= n; k++) {
        u32 ek = 1u << (k - 1);
        int c = 0;  // which basis vectors answer k-1 is made of
        if (k > 1) {
          u32 prev = 1u << (k - 2);
          if (reduce_by(V, prev) != 0) continue;
          for (int i = 0; i < V.d; i++) if (prev >> top(V.b[i]) & 1) c |= 1 << i;
        }
        auto push = [&](Board& W) {
          if (W.d > S) return;
          key_t128 kk = pack(W);
          if (seen.insert(kk).second) queue.push_back(kk);
        };
        if (V.d <= S - 1)  // a register to spare: add answer k into any mix of what is held
          for (int a = 0; a < (1 << V.d); a++) {
            u32 u = 0;
            for (int i = 0; i < V.d; i++) if (a >> i & 1) u ^= V.b[i];
            Board W = V; add(W, u ^ ek); push(W);
          }
        for (int f = 1; f < (1 << V.d); f++) {  // every register in use: the rest must still hold answer k-1 whole
          if (k > 1 && (__builtin_popcount(f & c) & 1)) continue;
          u32 u; Board W = hyperplane(V, f, u); add(W, u ^ ek); push(W);
        }
      }
    }
    printf("registers %d, squares %d, marks %d: farthest answer held whole = %d   (boards so far %zu)\n", S, n, m, far, seen.size());
    fflush(stdout);
    if (m == marks) break;
    level.clear();
    for (key_t128 kk : queue) {
      Board V = unpack(kk);
      for (int f = 1; f < (1 << V.d); f++) {
        u32 u; Board W = hyperplane(V, f, u);
        key_t128 w = pack(W);
        if (seen.insert(w).second) level.push_back(w);
      }
    }
  }
  return 0;
}
