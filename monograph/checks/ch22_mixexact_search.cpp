// The checks of ch22_mixexact.py, written to go further than Python can in
// the time the tests allow.  Nothing in the test suite runs this file.
//
// The machine is the one of ch22_xor_search.cpp: a board is the span V of
// what S registers hold, a subspace of F_2^n; a query at k is allowed when
// k = 1 or answer k-1 is held whole; a mark drops to a hyperplane of V.
//
// The walk reads a board from its farthest square back.  If what lies behind
// the square, with one register fewer, reaches the square beside it, the
// square is loose and is cleared out of every vector.  If not it is pinned
// and its vector is kept, with its free squares cleared.  What is kept is
// the frozen part.  With f registers to spare, the free squares are 1 to 2^f
// and the 2^f squares after each whole answer of the frozen part, and the
// reach is the highest such answer plus 2^f - 1.  A board is anchored when
// its frozen part has a whole answer on top and the rest washes out with all
// S registers.
//
//   g++ -O2 -std=c++17 -o ch22_mixexact_search ch22_mixexact_search.cpp
//   ./ch22_mixexact_search play 2 20 6      registers, squares, marks
//   ./ch22_mixexact_search play 3 18 4      about a minute
//   ./ch22_mixexact_search marks 4 44 2000000 1    registers, squares, tries, seed
//   ./ch22_mixexact_search marks 5 60 2000000 1
//
// "play" tries every play and checks, on every board reached with m marks:
// the reach is at most the wall, 2^S - 1 for m = 0 and 2^S - 1 + (m+1) 2^(S-2)
// after; an anchor is no further than (m+3) 2^(S-2); no square is more than
// one past the wall; nothing frozen is more than one past the wall for m - 1;
// no whole answer is past the reach; a query never changes the frozen part.
// It also checks the two lemmas about a mark, below, on every mark it makes.
//
// "marks" builds anchored boards with a far anchor, adds a vector, and checks
// on every hyperplane of the result: if the hyperplane is anchored at c, with
// c past 5 * 2^(S-2) and past everything frozen in the board, then the board
// is anchored too, and if the board is one whole answer alone, on a, then
// c <= a + 2^(S-2).
//
// Found: no failure.  play 2 20 6: 3, 5, 6, 7, 8, 9, 10.  play 3 18 4:
// 279,482 boards in 6,444 classes; 7, 11, 13, 15, 17; the farthest anchors
// 8, 10, 12, 14, which are the most allowed.  marks 3 24, 4 44 and 5 60 with
// two million tries each and seed 1: 111,409, 72,535 and 79,042 marks that
// leave a far anchor, of them 81,981, 50,545 and 54,143 from one whole
// answer alone, with c = a + 2^(S-2) exactly in 37,930, 11,208 and 4,911.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
static int S, n;
static long U;

// Reduced basis by lowest square; square k is bit k.
static vector<u64> rref(vector<u64> b) {
  vector<u64> out;
  for (u64 v : b) {
    for (u64 w : out) { u64 p = w & -w; if (v & p) v ^= w; }
    if (v) { u64 p = v & -v; for (auto& w : out) if (w & p) w ^= v; out.push_back(v); }
  }
  sort(out.begin(), out.end());
  return out;
}
// Reduced basis by highest square.
static vector<u64> rrefHigh(vector<u64> b) {
  vector<u64> out;
  for (u64 v : b) {
    for (u64 w : out) { u64 p = 1ULL << (63 - __builtin_clzll(w)); if (v & p) v ^= w; }
    if (v) { u64 p = 1ULL << (63 - __builtin_clzll(v)); for (auto& w : out) if (w & p) w ^= v; out.push_back(v); }
  }
  sort(out.begin(), out.end());
  return out;
}
struct VH { size_t operator()(const vector<u64>& v) const { size_t h = 0; for (u64 x : v) h = h * 1000003 ^ x; return h; } };
static bool has(const vector<u64>& B, u64 e) { for (u64 w : B) if (w == e) return true; return false; }
static int topbit(u64 x) { return 63 - __builtin_clzll(x); }

static vector<vector<u64>> queries(const vector<u64>& B) {
  vector<vector<u64>> out; int d = B.size();
  for (int k = 1; k <= n; k++) {
    u64 ek = 1ULL << k, ep = 1ULL << (k - 1);
    if (!(k == 1 || has(B, ep))) continue;
    int gi = -1; if (k > 1) for (int i = 0; i < d; i++) if (B[i] == ep) gi = i;
    for (u64 L = 1; L < (1ULL << d); L++) {
      if (gi >= 0 && (L >> gi & 1)) continue;
      vector<u64> nb = B; for (int i = 0; i < d; i++) if (L >> i & 1) nb[i] ^= ek;
      out.push_back(rref(nb));
    }
    if (d < S) { auto t = B; t.push_back(ek); t = rref(t); if ((int)t.size() > d) out.push_back(t); }
  }
  return out;
}
static vector<vector<u64>> marks(const vector<u64>& B) {
  vector<vector<u64>> out; int d = B.size();
  for (u64 mu = 1; mu < (1ULL << d); mu++) {
    vector<u64> nb; int j0 = -1;
    for (int i = 0; i < d; i++) { if (!(mu >> i & 1)) nb.push_back(B[i]); else if (j0 < 0) j0 = i; else nb.push_back(B[i] ^ B[j0]); }
    out.push_back(rref(nb));
  }
  return out;
}

struct Walk { vector<u64> P; long reach; u64 free; };
static map<pair<vector<u64>, int>, Walk> memo;
static Walk walk(vector<u64> V, int p) {
  V = rref(V); auto key = make_pair(V, p); auto it = memo.find(key); if (it != memo.end()) return it->second;
  Walk res;
  if (V.empty()) {
    res.reach = (1L << p) - 1; res.free = 0;
    for (long k = 1; k <= res.reach + 1 && k <= 62; k++) res.free |= 1ULL << k;
    memo[key] = res; return res;
  }
  auto Hb = rrefHigh(V); int a = -1, wi = -1;
  for (int i = 0; i < (int)Hb.size(); i++) if (topbit(Hb[i]) > a) { a = topbit(Hb[i]); wi = i; }
  u64 w = Hb[wi]; vector<u64> behind; for (int i = 0; i < (int)Hb.size(); i++) if (i != wi) behind.push_back(Hb[i]);
  Walk sub = walk(behind, p - 1);
  if (sub.reach >= a - 1) {                       // loose: clear the square
    vector<u64> Vb = behind; if (w != (1ULL << a)) Vb.push_back(w ^ (1ULL << a));
    res = walk(Vb, p); res.free |= 1ULL << a; memo[key] = res; return res;
  }
  u64 kept = w & ~sub.free;                       // pinned: keep the vector, free squares cleared
  vector<u64> P = sub.P; P.push_back(kept); res.P = rref(P); res.free = sub.free;
  u64 rest = kept & ~(1ULL << a); for (u64 x : sub.P) { u64 pv = x & -x; if (rest & pv) rest ^= x; }
  if (rest == 0) {                                // a whole answer
    long f = p - 1 - (long)sub.P.size(); res.reach = a + (1L << f) - 1;
    for (long k = a + 1; k <= res.reach + 1 && k <= 62; k++) res.free |= 1ULL << k;
  } else res.reach = sub.reach;
  memo[key] = res; return res;
}
// The anchor of a frozen part, or 0 if the board is not anchored.
static long anchor(const vector<u64>& P) {
  if (P.empty()) return 0;
  auto Hb = rrefHigh(P); int a = -1, wi = -1;
  for (int i = 0; i < (int)Hb.size(); i++) if (topbit(Hb[i]) > a) { a = topbit(Hb[i]); wi = i; }
  if (Hb[wi] != (1ULL << a)) return 0;
  vector<u64> low; for (int i = 0; i < (int)Hb.size(); i++) if (i != wi) low.push_back(Hb[i]);
  return walk(low, S).P.empty() ? a : 0;
}
static long topOf(const vector<u64>& B) { u64 s = 0; for (u64 x : B) s |= x; return s ? topbit(s) : 0; }
static string show(const vector<u64>& B) {
  string s = "{"; for (u64 w : B) { s += "["; bool f = 1; for (int k = 1; k <= 62; k++) if (w >> k & 1) { if (!f) s += ","; s += to_string(k); f = 0; } s += "]"; } return s + "}";
}

static long nBack = 0, badBack = 0, nLone = 0, badLone = 0, tight = 0; static int shown = 0;
static void checkMark(const vector<u64>& V, const vector<u64>& H) {
  Walk rK = walk(H, S); long c = anchor(rK.P); if (c <= 5 * U) return;
  Walk rV = walk(V, S); if (c <= topOf(rV.P)) return;
  nBack++; long a = anchor(rV.P);
  if (!a) { badBack++; if (shown++ < 10) printf("FAIL anchored after and not before: %s -> %s\n", show(V).c_str(), show(H).c_str()); return; }
  if (rV.P.size() == 1) {
    nLone++; if (c == a + U) tight++;
    if (c > a + U) { badLone++; if (shown++ < 10) printf("FAIL lone answer %ld, anchor after %ld: %s -> %s\n", a, c, show(V).c_str(), show(H).c_str()); }
  }
}

int main(int argc, char** argv) {
  if (argc < 5) { printf("usage: play S n M | marks S n tries seed\n"); return 2; }
  string mode = argv[1]; S = atoi(argv[2]); n = atoi(argv[3]); U = 1L << (S - 2);
  if (n > 60) { printf("at most 60 squares\n"); return 2; }
  long fails = 0;
  if (mode == "play") {
    int MM = atoi(argv[4]);
    unordered_map<vector<u64>, int, VH> least; deque<vector<u64>> dq; least[{}] = 0; dq.push_back({});
    auto push = [&](const vector<u64>& nb, int m2, int m) {
      auto it = least.find(nb);
      if (it == least.end()) { least[nb] = m2; if (m2 == m) dq.push_front(nb); else dq.push_back(nb); }
      else if (it->second > m2) { it->second = m2; dq.push_front(nb); }
    };
    while (!dq.empty()) {
      auto B = dq.front(); dq.pop_front(); int m = least[B];
      for (auto& x : queries(B)) push(x, m, m);
      if (m < MM) for (auto& x : marks(B)) push(x, m + 1, m);
    }
    vector<long> wall(MM + 1), far(MM + 1, 0), anch(MM + 1, 0), count(MM + 1, 0);
    for (int m = 0; m <= MM; m++) wall[m] = m == 0 ? 4 * U - 1 : (m + 5) * U - 1;
    long badReach = 0, badAnchor = 0, badSquare = 0, badFrozen = 0, badWhole = 0, badQuery = 0; set<vector<u64>> classes;
    for (auto& [B, m] : least) {
      Walk r = walk(B, S); classes.insert(r.P); count[m]++;
      if (r.reach > wall[m]) badReach++;
      if (topOf(B) > wall[m] + 1) badSquare++;
      if ((m == 0 && !r.P.empty()) || (m >= 1 && topOf(r.P) > wall[m - 1] + 1)) badFrozen++;
      long c = anchor(r.P); if (c) { anch[m] = max(anch[m], c); if (c > (m + 3) * U) badAnchor++; }
      for (u64 w : B) if (__builtin_popcountll(w) == 1) { long k = __builtin_ctzll(w); far[m] = max(far[m], k); if (k > r.reach) badWhole++; }
      for (auto& x : queries(B)) if (walk(x, S).P != r.P) badQuery++;
      if (m < MM) for (auto& H : marks(B)) checkMark(B, H);
      if (memo.size() > 4000000) memo.clear();
    }
    fails = badReach + badAnchor + badSquare + badFrozen + badWhole + badQuery + badBack + badLone;
    printf("S=%d n=%d: %zu boards in %zu classes\n", S, n, least.size(), classes.size());
    long best = 0, bestAnchor = 0;
    for (int m = 0; m <= MM; m++) {
      best = max(best, far[m]); bestAnchor = max(bestAnchor, anch[m]);
      printf("  %d marks: %ld boards first reached; farthest whole answer %ld; wall %ld; farthest anchor %ld, allowed %ld\n",
             m, count[m], best, wall[m], bestAnchor, m ? (m + 3) * U : 0);
    }
    printf("  past the wall %ld, anchor too far %ld, square too far %ld, frozen too far %ld, whole past reach %ld, query changed the frozen part %ld\n",
           badReach, badAnchor, badSquare, badFrozen, badWhole, badQuery);
  } else {
    long tries = atol(argv[4]); mt19937_64 rng(argc > 5 ? atol(argv[5]) : 1);
    auto rnd = [&](long lo, long hi) { return lo + (long)(rng() % (u64)(hi - lo + 1)); };
    for (long it = 0; it < tries; it++) {
      long c = rnd(5 * U + 1, min<long>(n - 1, 9 * U)); int dl = rng() % (S - 1); vector<u64> H;
      for (int i = 0; i < dl; i++) {
        u64 v = 0; int sz = 1 + rng() % 3;
        for (int j = 0; j < sz; j++) { int md = rng() % 4; long p = md == 0 ? rnd(1, 2 * U) : md == 1 ? rnd(1, 4 * U) : md == 2 ? rnd(U, 3 * U) : rnd(1, U + 1); v ^= 1ULL << p; }
        if (v) H.push_back(v);
      }
      u64 t = 1ULL << c; { int sz = rng() % 3; for (int j = 0; j < sz; j++) t ^= 1ULL << rnd(1, 4 * U); } H.push_back(t);
      if (rng() % 2) { u64 v = 0; int sz = 1 + rng() % 2; for (int j = 0; j < sz; j++) v ^= 1ULL << rnd(c + 1, min<long>(n, c + 2 * U)); if (v) H.push_back(v); }
      H = rref(H); if ((int)H.size() > S - 1) continue;
      vector<u64> V = H; u64 z = 0; int sz = 1 + rng() % 3;
      for (int j = 0; j < sz; j++) {
        int md = rng() % 6;
        long p = md == 0 ? rnd(1, 2 * U) : md == 1 ? rnd(c - 2 * U, c - 1) : md == 2 ? rnd(c - U, c - 1) : md == 3 ? rnd(1, n) : md == 4 ? rnd(2 * U + 1, c - 1) : rnd(c + 1, min<long>(n, c + 2 * U));
        if (p < 1) p = 1; z ^= 1ULL << p;
      }
      V.push_back(z); V = rref(V); if (V.size() != H.size() + 1) continue;
      for (auto& K : marks(V)) checkMark(V, K);
      if (memo.size() > 3000000) memo.clear();
    }
    fails = badBack + badLone;
  }
  printf("marks that leave a far anchor past everything frozen: %ld, anchored before in all but %ld; from one whole answer alone: %ld, further than one step %ld, exactly one step %ld\n",
         nBack, badBack, nLone, badLone, tight);
  printf("failures: %ld\n", fails);
  return fails ? 1 : 0;
}
