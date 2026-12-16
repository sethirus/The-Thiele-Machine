// Exhaust the complete tree up to swapping siblings. A paid move
// connects two components of the free graph. Enumerate those links only
// from the component containing the empty board.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
namespace {
using Id = uint32_t;
using N = uint64_t;
constexpr int maxh = 7, stock = 9;
void check(bool b) {
  if (!b)
    throw logic_error("invalid tree census");
}
// weight is the base-two logarithm of the number of numbered boards.
// Adding a top penny gives no extra orientation. Unequal child shapes
// can be exchanged, multiplying the number of boards by precisely two.
struct Shape {
  Id left, right;
  int8_t weight, leftload;
  bool top;
};
// Counts and indices local to each (height, load). Within a fixed
// split use a rectangle for unequal loads, a triangle for equal loads.
Id count_at[maxh + 1][stock + 1], start[maxh + 1][stock + 1][2][stock + 1];
vector<Shape> shapes[maxh + 1][stock + 1];
N triangle(N n) { return n * (n + 1) / 2; }
Id rank_at(int h, int n, bool top, int l, Id a, Id b) {
  int r = n - top - l;
  if (l > r || (l == r && a > b)) {
    swap(l, r);
    swap(a, b);
  }
  return start[h][n][top][l] + a +
         (l == r ? triangle(b) : b * count_at[h - 1][l]);
}
template <class F> void boards(int h, int n, F act) {
  Id i = 0;
  for (int t = 0; t <= min(n, 1); t++)
    for (int l = 0; 2 * l <= n - t; l++) {
      int r = n - t - l;
      auto &L = shapes[h - 1][l];
      auto &R = shapes[h - 1][r];
      check(i == start[h][n][t][l]);
      for (Id b = 0; b < R.size(); b++) {
        Id end = l == r ? b + 1 : L.size();
        for (Id a = 0; a < end; a++) {
          int exp = L[a].weight + R[b].weight + (l != r || a != b);
          Shape z{a, b, int8_t(exp), int8_t(l), bool(t)};
          act(i++, z);
        }
      }
    }
  check(i == count_at[h][n]);
}

struct Down {
  array<Id, stock> to;
  unsigned mask = 0, len = 0;
  void put(Id v, bool paid) {
    if (paid)
      mask |= 1u << len;
    to[len++] = v;
  }
};
vector<Down> cached[maxh][stock + 1];
Down lifts(int h, int n, const Shape &z) {
  Down d;
  if (n == 0)
    return d;
  if (h == 0) {
    d.put(0, false);
    return d;
  }
  int l = z.leftload, r = n - z.top - l;
  Id a = z.left, b = z.right;
  auto &L = shapes[h - 1][l][a];
  auto &R = shapes[h - 1][r][b];
  if (z.top)
    d.put(rank_at(h, n - 1, false, l, a, b), !L.top || !R.top);
  auto child = [&](int k, Id u, Id v, const Shape &x) {
    if (!k)
      return;
    Down tmp;
    if (cached[h - 1][k].empty())
      tmp = lifts(h - 1, k, x);
    const Down &y = cached[h - 1][k].empty() ? tmp : cached[h - 1][k][u];
    for (unsigned j = 0; j < y.len; j++)
      d.put(rank_at(h, n - 1, z.top, k - 1, y.to[j], v), (y.mask >> j) & 1);
  };
  child(l, a, b, L);
  child(r, b, a, R);
  return d;
}
void build(int limit) {
  for (int i = 0; i < 2; i++) {
    count_at[0][i] = 1;
    shapes[0][i].push_back({0, 0, 0, 0, bool(i)});
  }
  for (int h = 1; h <= limit; h++)
    for (int n = 0; n <= stock; n++) {
      N size = 0;
      for (int t = 0; t <= min(n, 1); t++)
        for (int l = 0; 2 * l <= n - t; l++) {
          int r = n - t - l;
          start[h][n][t][l] = size;
          N a = count_at[h - 1][l], b = count_at[h - 1][r];
          size += l == r ? triangle(a) : a * b;
          check(size < UINT32_MAX);
        }
      count_at[h][n] = size;
      if (h < limit) {
        shapes[h][n].reserve(size);
        boards(h, n, [&](Id i, const Shape &x) {
          check(rank_at(h, n, x.top, x.leftload, x.left, x.right) == i);
          shapes[h][n].push_back(x);
        });
      }
    }
  for (int h = 0; h < limit; h++)
    for (int n = 0; n <= stock; n++) {
      // The 60,697,981 nine-penny children at height six are
      // cheaper to expand on demand.
      if (h == 6 && n == stock)
        continue;
      auto &table = cached[h][n];
      table.reserve(shapes[h][n].size());
      for (auto x : shapes[h][n]) {
        auto d = lifts(h, n, x);
        check(d.len == unsigned(n));
        for (unsigned j = 0; j < d.len; j++)
          check(d.to[j] < count_at[h][n - 1]);
        table.push_back(d);
      }
    }
}
struct Forest {
  vector<Id> p;
  explicit Forest(Id n) : p(n) { iota(p.begin(), p.end(), 0); }
  Id find(Id i) {
    while (i != p[i]) {
      p[i] = p[p[i]];
      i = p[i];
    }
    return i;
  }
  void join(Id i, Id j) {
    i = find(i);
    j = find(j);
    if (i != j)
      p[max(i, j)] = min(i, j);
  }
};
void census(int h, int s) {
  array<Id, stock + 1> offset{};
  Id total = 0;
  for (int n = 0; n < s; n++) {
    offset[n] = total;
    total += count_at[h][n];
  }
  Forest f(total);
  // A full board need not stay in the forest. Its free downward
  // neighbours all belong to one component. Without any, it is isolated.
  for (int n = 1; n <= s; n++)
    boards(h, n, [&](Id i, const Shape &x) {
      Down d = lifts(h, n, x);
      Id a = n < s ? offset[n] + i : total;
      for (int j = 0; j < n; j++)
        if (!((d.mask >> j) & 1)) {
          Id b = offset[n - 1] + d.to[j];
          if (a == total)
            a = b;
          else
            f.join(a, b);
        }
    });
  if (h == 7)
    cerr << "free edges done" << endl;
  // Every nontrivial pointer is downward. The increasing sweep
  // leaves every pointer equal to its component minimum.
  for (Id i = 0; i < total; i++) {
    f.find(i);
    check(f.p[f.p[i]] == f.p[i]);
  }
  vector<bool> paid(total);
  auto component = [&](int n, Id i, const Down &d) {
    if (n < s)
      return f.p[offset[n] + i];
    for (int j = 0; j < n; j++)
      if (!((d.mask >> j) & 1))
        return f.p[offset[n - 1] + d.to[j]];
    return total;
  };
  for (int n = 1; n <= s; n++)
    boards(h, n, [&](Id i, const Shape &x) {
      Down d = lifts(h, n, x);
      // Seeding another paid edge from a nonzero marked
      // component here would silently permit multiple marks.
      if (component(n, i, d) == 0)
        for (int j = 0; j < n; j++)
          if ((d.mask >> j) & 1)
            paid[f.p[offset[n - 1] + d.to[j]]] = true;
    });
  if (h == 7)
    cerr << "paid edges done" << endl;
  N orbits[2] = {}, labels[2] = {}, roots[2] = {}, alone[2] = {}, choose = 1;
  for (int n = 0; n <= s; n++) {
    // Every load, including unreachable boards, must recover
    // the ordinary binomial coefficient after expanding orbits.
    N all = 0;
    boards(h, n, [&](Id i, const Shape &x) {
      check(x.weight >= 0 && x.weight < 64);
      N copies = N(1) << x.weight;
      all += copies;
      Id c = n < s ? f.p[offset[n] + i] : component(n, i, lifts(h, n, x));
      if (c == total || (c != 0 && !paid[c]))
        return;
      int q = c != 0;
      orbits[q]++;
      labels[q] += copies;
      if (x.top) {
        roots[q] += copies;
        if (n == 1)
          alone[q] += copies;
      }
    });
    check(all == choose);
    if (choose)
      choose = choose * ((1u << (h + 1)) - 1 - n) / (n + 1);
  }
  cout << s << " " << h;
  for (auto x : {orbits, labels, roots, alone})
    cout << " " << x[0] << " " << x[1];
  cout << endl;
}
} // namespace
int main(int argc, char **argv) {
  if (argc > 2 || (argc == 2 && string(argv[1]) != "--small"))
    return 2;
  const int limit = argc == 2 ? 3 : maxh;
  build(limit);
  for (int s = 3; s <= stock; s++)
    for (int h = 1; h <= min(limit, s - 2); h++)
      census(h, s);
}
