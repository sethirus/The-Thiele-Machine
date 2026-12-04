// The first part of ch22_mixwall.py, written to do four registers in seconds
// where Python takes an hour.  Nothing in the test suite runs this file.
//
// A board is the span V of what S registers hold, a subspace of F_2^n, where
// coordinate k stands for answer k.  A query at k is allowed when k = 1 or
// answer k-1 is whole (e_{k-1} in V), and may replace V by any board V' with
// V + <e_k> = V' + <e_k> that still holds answer k-1 whole.  Nothing is ever
// erased.  The search is run twice: once with every query, and once with no
// leave, that is, with no query at an answer that is mixed in with others,
// and no query that turns a whole answer straight into a mixed one.
//
//   g++ -O2 -std=c++17 -o ch22_mixwall_search ch22_mixwall_search.cpp
//   ./ch22_mixwall_search 4 16
//
// Found: 13, 886 and 1683569 boards for two, three and four registers with
// answers up to 4, 8 and 16; the same boards, to the last one, with no leave;
// farthest whole answer 3, 7 and 15; and under every board a board of the
// penny game that it can be read against and that holds every whole answer.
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
struct Board { u32 b[5]; int d; };  // a reduced basis, largest leading bit first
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
enum { NOWHERE, MIXED, WHOLE };
static int status(const Board& V, u32 e) {
  if (reduce_by(V, e) == 0) return WHOLE;
  for (int i = 0; i < V.d; i++) if (V.b[i] & e) return MIXED;
  return NOWHERE;
}
static size_t search(bool leaves, int& far, unordered_set<key_t128, KeyHash>& seen) {
  vector<key_t128> queue;
  Board empty; empty.d = 0;
  seen.insert(pack(empty)); queue.push_back(pack(empty));
  size_t head = 0; far = 0;
  while (head < queue.size()) {
    Board V = unpack(queue[head++]);
    for (int k = 1; k <= n; k++) {
      u32 ek = 1u << (k - 1), prev = k > 1 ? ek >> 1 : 0;
      int before = status(V, ek);
      if (before == WHOLE) far = max(far, k);
      if (k > 1 && reduce_by(V, prev) != 0) continue;
      if (!leaves && before == MIXED) continue;
      Board M = V; add(M, ek);  // V + <e_k>; every V' is M or a hyperplane of M that misses e_k
      auto push = [&](const Board& W) {
        if (W.d > S) return;
        if (k > 1 && reduce_by(W, prev) != 0) return;
        if (!leaves && before == WHOLE && status(W, ek) != NOWHERE) return;
        key_t128 kk = pack(W);
        if (seen.insert(kk).second) queue.push_back(kk);
      };
      push(M);
      for (int f = 1; f < (1 << M.d); f++) {
        int p = __builtin_ctz(f);
        Board W; W.d = 0;
        for (int i = 0; i < M.d; i++) if (i != p) add(W, (f >> i & 1) ? (M.b[i] ^ M.b[p]) : M.b[i]);
        if (reduce_by(W, ek) != 0) push(W);
      }
    }
  }
  return seen.size();
}
static int rank_of(u32* v, int d) {
  int r = 0;
  for (int i = 0; i < d; i++) {
    u32 x = v[i];
    if (!x) continue;
    r++;
    u32 low = x & (~x + 1);
    for (int j = i + 1; j < d; j++) if (v[j] & low) v[j] ^= x;
  }
  return r;
}
int main(int argc, char** argv) {
  if (argc < 3) { fprintf(stderr, "usage: %s registers answers\n", argv[0]); return 2; }
  S = atoi(argv[1]); n = atoi(argv[2]);
  if (S < 1 || S > 4 || n < 1 || n > 30) { fprintf(stderr, "registers 1 to 4, answers 1 to 30\n"); return 2; }
  unordered_set<key_t128, KeyHash> full, plain;
  int far_full, far_plain;
  size_t a = search(true, far_full, full), b = search(false, far_plain, plain);
  bool same = a == b;
  for (key_t128 k : plain) if (!full.count(k)) same = false;
  // the penny game's boards, as sets of squares
  set<u32> pennies; vector<u32> todo = {0}; pennies.insert(0);
  while (!todo.empty()) {
    u32 B = todo.back(); todo.pop_back();
    for (int k = 1; k <= n; k++) {
      if (k > 1 && !(B >> (k - 2) & 1)) continue;
      u32 C = B ^ (1u << (k - 1));
      if (__builtin_popcount(C) <= S && pennies.insert(C).second) todo.push_back(C);
    }
  }
  // under every board, a penny board it can be read against, holding every whole answer
  size_t bare = 0;
  for (key_t128 k : full) {
    Board V = unpack(k);
    u32 wholes = 0;
    for (int j = 1; j <= n; j++) if (reduce_by(V, 1u << (j - 1)) == 0) wholes |= 1u << (j - 1);
    bool under = false;
    for (u32 B : pennies) {
      if (__builtin_popcount(B) != V.d || (wholes & ~B)) continue;
      u32 v[5];
      for (int i = 0; i < V.d; i++) v[i] = V.b[i] & B;
      if (rank_of(v, V.d) == V.d) { under = true; break; }
    }
    if (!under) bare++;
  }
  printf("registers %d, answers up to %d: %zu boards with every query, %zu with no leave, %s; farthest whole answer %d and %d; "
         "%zu penny boards; boards with no penny board under them: %zu\n",
         S, n, a, b, same ? "the same boards" : "NOT the same boards", far_full, far_plain, pennies.size(), bare);
  return same && bare == 0 ? 0 : 1;
}
