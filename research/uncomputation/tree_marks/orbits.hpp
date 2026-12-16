// Shared enumeration of tree shapes. Set capacity (maximum array
// length) and stock (places in this instance) before including it.
// Call build exactly once per process, before enumerating any boards.
#pragma once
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
constexpr int maxh = 7;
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
Id count_at[maxh + 1][capacity + 1],
    start[maxh + 1][capacity + 1][2][capacity + 1];
vector<Shape> shapes[maxh + 1][capacity + 1];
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
  array<Id, capacity> to;
  unsigned mask = 0, len = 0;
  void put(Id v, bool paid) {
    if (paid)
      mask |= 1u << len;
    to[len++] = v;
  }
};
vector<Down> cached[maxh][capacity + 1];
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
  check(1 <= limit && limit <= maxh && 1 <= stock && stock <= capacity &&
        capacity <= 31);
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
} // namespace
