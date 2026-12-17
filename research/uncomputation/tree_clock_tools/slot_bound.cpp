#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
struct Card {
  int load, root;
  vector<int> edge;
};
using Graph = vector<Card>;
// Exhaustive lower bound for an unmarked tree. See slot_bound.md.
// A card may identify different boards. Its union of legal exits can
// make the clock too fast. The output is never an upper witness.
constexpr int absolute_max = 17, max_width = 10;
int cap, width;
bool audit, refined;
void require(bool pass, const char *reason) {
  if (!pass)
    throw logic_error(reason);
}

template<bool detail, int max_stock = 16>
Graph combine(const Graph &g, int first, int h) {
  if (g.size() > 22000)
    throw runtime_error("child graph too large");
  int m = g.size(), ns = m * m;
  // Swap the two children into sorted order after every edge. The root
  // bit and both child indices completely describe an ungrouped cell.
  auto edges = [&](int v, auto f) {
    int b = v / ns, i = v / m % m, j = v % m;
    if (g[i].root && g[j].root)
      f((1 - b) * ns + i * m + j);
    for (int k : g[i].edge)
      f(b * ns + min(j, k) * m + max(j, k));
    if (i != j)
      for (int k : g[j].edge)
        f(b * ns + min(i, k) * m + max(i, k));
  };
  auto load = [&](int u) { return u / ns + g[u / m % m].load + g[u % m].load; };
  vector<int> index(2 * ns, -1), raw{0};
  index[0] = 0;
  for (size_t i = 0; i < raw.size(); i++)
    edges(raw[i], [&](int u) {
      if (index[u] < 0 && load(u) <= cap) {
        index[u] = raw.size();
        raw.push_back(u);
      }
    });
  cerr << "height " << h << " cells " << raw.size() << " ";
  // Distances only split ties. Load and the root bit must agree.
  // Zero means unreachable, so store each actual distance plus one.
  using Key = array<unsigned short, max_stock + (detail ? (max_stock == 17 ? 76 : 45) : 9)>;
  vector<Key> key(raw.size());
  for (size_t i = 0; i < raw.size(); i++) {
    key[i][0] = load(raw[i]);
    key[i][1] = raw[i] / ns;
  }
  for (int s = cap; s >= first; s--) {
    int col = s + 1;
    vector<int> q{0};
    key[0][col] = 1;
    for (size_t t = 0; t < q.size(); t++) {
      int i = q[t];
      edges(raw[i], [&](int u) {
        int j = index[u];
        if (j >= 0 && !key[j][col] && key[j][0] <= s) {
          if (key[i][col] == numeric_limits<unsigned short>::max())
            throw overflow_error("card distance");
          key[j][col] = key[i][col] + 1;
          q.push_back(j);
        }
      });
    }
  }
  // Extra distance columns follow checked/twelve_slots.py. Search from
  // tiny boards at height four. At five, allow a budget change at
  // a small board and charge the cost of getting to it first.
  if (h >= 4) {
    auto refine = [&](int col, int from, int budget, int cut) {
      vector<vector<int>> q(2048);
      for (int i = 0; i < (int)raw.size(); i++)
        if (key[i][0] <= cut && (!from || key[i][from + 1])) {
          int d = from ? key[i][from + 1] : 1;
          key[i][col] = d;
          q.at(d).push_back(i);
        }
      for (int d = 1; d < 2048; d++)
        for (int i : q[d]) {
          if (key[i][col] != d)
            continue;
          edges(raw[i], [&](int u) {
            int j = index[u];
            if (j >= 0 && (!key[j][col] || key[j][col] > d + 1) &&
                key[j][0] <= budget) {
              key[j][col] = d + 1;
              q.at(d + 1).push_back(j);
            }
          });
        }
    };
    if (h == 4) {
      refine(max_stock + 2, 0, 10, 1);
      if (cap >= 13) {
        refine(max_stock + 3, 0, 9, 1);
        refine(max_stock + 4, 0, 11, 1);
      }
    }
    if (h == 5 && cap >= 9) {
      refine(max_stock + 2, 9, 6, 3);
      if (cap >= 13) {
        refine(max_stock + 3, 10, 7, 3);
        refine(max_stock + 4, 11, 8, 4);
        // Endpoints with two or three occupied sites are especially
        // cheap to exchange by mistake in the largest tables.
        if (refined) {
          refine(max_stock + 5, cap - 1, cap - 5, 3);
          refine(max_stock + 6, cap, cap - 3, 3);
          refine(max_stock + 7, cap, cap - 4, 2);
          refine(max_stock + 8, cap - 1, cap - 5, 2);
          // Extra columns distinguish boards with different costs of
          // reaching them after one or two reductions in available space.
          if constexpr (detail && max_stock == 17) {
            // Follow successive stock reductions on the cheap load profiles
            // of the nine-peak control. These split ties only. No path is
            // required to use one of these budgets or change points.
            struct Drop { int source, budget, cut; };
            constexpr Drop drops[] = {
                {15, 12, 2}, {25, 11, 4}, {26, 10, 5}, {27, 9, 6},
                {14, 12, 2}, {29, 11, 4}, {30, 10, 5}, {31, 9, 6},
                {17, 15, 2}, {33, 13, 5}, {34, 12, 6}, {35, 11, 7},
                {36, 10, 8}, {16, 14, 2}, {38, 12, 4}, {39, 11, 5},
                {40, 10, 6}, {41, 9, 7}, {15, 14, 1}, {43, 12, 2},
                {44, 11, 4}, {45, 10, 5}, {46, 9, 6}, {16, 15, 1},
                {48, 14, 2}, {49, 12, 4}, {50, 11, 5}, {51, 10, 6},
                {52, 9, 7}, {17, 16, 1}, {16, 12, 1}, {15, 11, 1},
                {17, 16, 2}, {57, 15, 3}, {16, 11, 3}, {59, 9, 5},
                {15, 11, 3}, {61, 9, 5}, {17, 14, 1}, {63, 12, 6},
                {64, 11, 8}, {16, 13, 1}, {66, 11, 5}, {67, 10, 7},
                {16, 15, 2}, {69, 11, 3}, {70, 9, 5}, {14, 13, 1},
                {72, 11, 5}, {73, 10, 7}, {13, 11, 5}, {75, 10, 7},
                {16, 12, 3}, {77, 8, 5}, {15, 12, 3}, {79, 8, 5},
                {63, 12, 5}, {66, 11, 4}, {82, 10, 8}, {16, 15, 3},
                {63, 12, 2}, {17, 15, 1}, {16, 12, 2}, {16, 11, 1},
                {13, 11, 1}, {57, 14, 3}, {43, 12, 3},
            };
            static_assert(sizeof(drops) / sizeof(Drop) == 67);
            int column = max_stock + 9;
            for (auto d : drops) {
              require(d.source + 1 < column, "missing earlier price");
              refine(column++, d.source, d.budget, d.cut);
            }
          } else if constexpr (detail) {
            struct Drop { int source, budget, cut; };
            constexpr Drop drops[] = {
                {15, 12, 2}, {15, 10, 5}, {16, 12, 4},
                {15, 9, 6}, {16, 10, 6}, {15, 8, 7},
                {16, 9, 7}, {15, 10, 4}, {15, 10, 3},
                {13, 9, 3}, {14, 9, 3}, {16, 13, 1},
                {16, 14, 1}, {14, 8, 5}, {13, 7, 5},
                {15, 11, 2}, {15, 12, 1}, {15, 7, 4},
                {14, 7, 4}, {15, 10, 6}, {16, 15, 1},
                {15, 14, 1}, {15, 14, 2}, {15, 14, 3},
                {16, 7, 4}, {15, 11, 1}, {14, 11, 1},
                {13, 11, 1}, {12, 11, 1}, {12, 11, 9},
                {11, 10, 8}, {max_stock + 24, 11, 9}, {max_stock + 33, 10, 8},
                {max_stock + 34, 10, 8}, {max_stock + 35, 10, 8}, {max_stock + 36, 10, 8},
            };
            static_assert(sizeof(drops) / sizeof(Drop) == 36);
            int column = max_stock + 9;
            for (auto d : drops) {
              // refine reads column source + 1, which must already exist.
              require(d.source + 1 < column, "missing earlier price");
              refine(column++, d.source, d.budget, d.cut);
            }
          }
        }
      }
    }
  }
  Graph out;
  map<Key, int> ids;
  vector<int> dest;
  for (auto &k : key) {
    auto r = ids.emplace(k, out.size());
    if (r.second)
      out.push_back({k[0], k[1], {}});
    dest.push_back(r.first->second);
  }
  vector<set<int>> arcs(out.size());
  for (size_t i = 0; i < raw.size(); i++)
    edges(raw[i], [&](int u) {
      if (index[u] >= 0)
        arcs[dest[i]].insert(dest[index[u]]);
    });
  long long e = 0;
  for (size_t i = 0; i < out.size(); i++) {
    out[i].edge.assign(arcs[i].begin(), arcs[i].end());
    e += arcs[i].size();
  }
  cerr << "cards " << out.size() << " arcs " << e << endl;
  // Check the cover using both ordered child moves, even on the
  // diagonal. This check has no distance or grouping rule to trust.
  if (audit) {
    require(dest[0] == 0, "bad empty card");
    for (size_t z = 0; z < raw.size(); z++) {
      int b = raw[z] / ns, i = raw[z] / m % m, j = raw[z] % m;
      const Card &v = out[dest[z]];
      require(v.load == g[i].load + g[j].load + b && v.root == b, "wrong card");
      auto cover = [&](int top, int x, int y) {
        if (top + g[x].load + g[y].load > cap)
          return;
        if (x > y)
          swap(x, y);
        int w = index[(top * m + x) * m + y];
        require(w >= 0 && binary_search(v.edge.begin(), v.edge.end(), dest[w]),
                "missing transition");
      };
      for (int x : g[i].edge)
        cover(b, x, j);
      for (int y : g[j].edge)
        cover(b, i, y);
      if (g[i].root && g[j].root)
        cover(b ^ 1, i, j);
    }
  }
  return out;
}
using P = array<unsigned char, max_width>;
// Each peak is smaller than 128. Subtract independently in eight
// byte lanes. The mask prevents borrows between adjacent entries.
uint64_t packed(const P &p) {
  uint64_t z;
  static_assert(sizeof(z) + 2 == max_width);
  std::memcpy(&z, p.data(), sizeof(z));
  return z;
}
bool dom(const P &a, const P &b) {
  constexpr uint64_t mask = 0x8080808080808080ULL;
  return a[9] <= b[9] && a[8] <= b[8] && (((packed(b) | mask) - packed(a)) & mask) == mask;
}
struct Offer {
  P p;
  int t;
};
using Paths = vector<vector<Offer>>;
Paths offers(const Graph &g) {
  // Each coordinate remembers the peak since the last dip below
  // that level. At most width levels can affect the clipped test.
  Paths paths(g.size());
  // Only the lowest peaks seen so far can reject a later arrival.
  // Keep each earlier price in paths, even if a slower walk later
  // improves its peaks. Equal-time arrivals compete before expansion.
  vector<vector<P>> low(g.size()), pending(g.size());
  low[0].push_back({});
  pending[0].push_back({});
  vector<int> layer{0};
  int t = 0;
  while (!layer.empty()) {
    vector<int> later;
    for (int i : layer) {
      auto &now = pending[i];
      for (auto &p : now)
        paths[i].push_back({p, t});
      for (int j : g[i].edge) {
        int n = g[j].load;
        if (!n)
          continue;
        auto &v = low[j];
        auto &next = pending[j];
        for (auto q : now) {
          if (n < width)
            q[n] = 0;
          for (int k = 0; k < min(n, width); k++)
            q[k] = max({int(q[k]), n, cap - 1 - width});
          if (any_of(v.rbegin(), v.rend(),
                     [&](const P &p) { return dom(p, q); }))
            continue;
          auto dominated = [&](const P &p) { return dom(q, p); };
          v.erase(remove_if(v.begin(), v.end(), dominated), v.end());
          v.push_back(q);
          // Edges change load by one. Every arrival at j has the
          // parity of its load, so next contains only time t+1.
          if (next.empty())
            later.push_back(j);
          next.erase(remove_if(next.begin(), next.end(), dominated),
                     next.end());
          next.push_back(q);
        }
      }
      now.clear();
    }
    t++;
    layer.swap(later);
  }
  return paths;
}
constexpr int inf = numeric_limits<int>::max() / 4;

// Independently check the covering inequalities using ten lanes
// of six bits. Entries are below 32, so adding the high bits
// before subtraction prevents both carries and borrows between lanes.
void check_paths(const Graph &g, const Paths &paths) {
  static_assert(max_width * 6 <= 64 && absolute_max < 32);
  uint64_t high = 0;
  for (int i = 0; i < max_width; ++i)
    high = (high << 6) | 32;
  auto pack = [](const P &p) {
    uint64_t v = 0;
    for (int x : p)
      v = (v << 6) + x;
    return v;
  };
  require(paths[0].size() == 1 && paths[0][0].t == 0 && paths[0][0].p == P{},
          "no start");
  vector<vector<pair<int, uint64_t>>> rows(g.size());
  for (size_t i = 0; i < g.size(); i++)
    for (auto &x : paths[i]) {
      require(x.t >= 0 && x.t < inf / 4, "invalid price");
      for (int k = 0; k < max_width; k++) {
        int a = x.p[k];
        if (k > 0)
          require(x.p[k - 1] >= a, "peaks out of order");
        require(k < min(width, g[i].load) ? a >= g[i].load && a <= cap : a == 0,
                "invalid peak");
      }
      rows[i].emplace_back(x.t, pack(x.p));
    }
  // Sort the target offers by price ourselves. For each arrow,
  // admit only targets affordable at this step and check whether
  // one of them covers the requested peaks. An admitted target
  // can be retired once another admitted target beats all its peaks.
  for (auto &r : rows)
    sort(r.begin(), r.end());
  vector<uint64_t> eligible;
  for (size_t i = 0; i < g.size(); i++)
    for (int j : g[i].edge) {
      int n = g[j].load;
      eligible.clear();
      size_t next = 0;
      int prev = -1;
      for (const auto &x : paths[i]) {
        P goal{};
        for (int u = 0; u < min(n, width); u++)
          goal[u] = max({int(x.p[u]), n, cap - 1 - width});
        uint64_t limit = high + pack(goal);
        const auto &r = rows[j];
        require(x.t >= prev, "out of order price");
        prev = x.t;
        while (next < r.size() && r[next].first <= x.t + 1) {
          uint64_t value = r[next++].second;
          eligible.erase(remove_if(eligible.begin(), eligible.end(),
                                   [&](uint64_t z) {
                                     return ((high + z - value) & high) == high;
                                   }),
                         eligible.end());
          eligible.push_back(value);
        }
        require(
            any_of(eligible.rbegin(), eligible.rend(),
                   [&](uint64_t z) { return ((limit - z) & high) == high; }),
            "uncovered offer");
      }
    }
}
// Independent last-placement calculation. Compare every pair of
// active words directly by the two-index conflict test. No largest
// partner, sorted offer assumption or prefix-minimum recursion.
void check_pairs(const Graph &g, const Paths &paths, const vector<int> &bills) {
  map<P, int> ids;
  auto id = [&](P p, int supply) {
    for (auto &x : p)
      x = max(0, int(x) + width - supply);
    return ids.emplace(p, ids.size()).first->second;
  };
  vector<vector<pair<int, int>>> out(g.size()), back(g.size());
  for (size_t i = 0; i < g.size(); i++) {
    if (!g[i].root || g[i].load + 2 > cap)
      continue;
    map<int, int> a, b;
    auto put = [](auto &m, int k, int t) {
      auto r = m.emplace(k, t);
      if (!r.second)
        r.first->second = min(r.first->second, t);
    };
    for (auto &x : paths[i]) {
      put(a, id(x.p, cap), x.t);
      if (x.p[0] <= cap - 1)
        put(b, id(x.p, cap - 1), x.t);
    }
    out[i].assign(a.begin(), a.end());
    back[i].assign(b.begin(), b.end());
  }
  int k = ids.size();
  vector<vector<int>> ok(k);
  for (auto &[x, i] : ids)
    for (auto &[y, j] : ids) {
      bool good = true;
      for (int u = 1; u <= width; u++)
        for (int v = 1; v <= width; v++)
          if (x[u - 1] + v > width && y[v - 1] + u > width)
            good = false;
      if (good)
        ok[i].push_back(j);
    }
  vector<vector<int>> prices(cap, vector<int>(k * k, inf));
  for (size_t i = 0; i < g.size(); i++) {
    for (auto [x, t] : out[i])
      for (auto [y, u] : back[i]) {
        int &v = prices[g[i].load][x * k + y];
        v = min(v, t + u);
      }
  }
  vector<int> actual(bills.size(), inf);
  for (int m = 1; m <= cap - 2; m++) {
    // Match outgoing and returning words separately for this load.
    vector<int> tmp(k * k, inf), right(k * k, inf);
    for (int x = 0; x < k; x++)
      for (int a : ok[x])
        for (int b = 0; b < k; b++)
          tmp[x * k + b] = min(tmp[x * k + b], prices[m][a * k + b]);
    for (int x = 0; x < k; x++)
      for (int y = 0; y < k; y++)
        for (int b : ok[y])
          right[x * k + y] = min(right[x * k + y], tmp[x * k + b]);
    for (int n = 1; n <= m && n + m < cap; n++)
      for (int z = 0; z < k * k; z++)
        actual[n - 1] = min(actual[n - 1], prices[n][z] + 1 + right[z]);
  }
  require(actual == bills, "direct conflict table disagrees");
}
// A word of load n has exactly min(width,n) working entries.
// Each live peak is at least n. Only allocate that rectangle.
struct Words {
  // For a load n the other branch has at most cap-1-n
  // entries. Nothing below supply - depth can conflict with one.
  int len, depth, bottom;
  vector<P> words;
  vector<pair<int, int>> pred;
  map<P, int> ids;
  void append(P p, int i, int top) {
    if (i == len) {
      ids.emplace(p, words.size());
      words.push_back(p);
      return;
    }
    for (int j = bottom; j <= top; j++) {
      p[i] = j;
      append(p, i + 1, j);
    }
  }
  Words(int n, int supply)
      : len(min(n, width)), depth(min(width, cap - 1 - n)),
        bottom(max(0, n + depth - supply)) {
    append({}, 0, depth);
    for (int i = 0; i < int(words.size()); i++) {
      auto p = words[i];
      for (int u = 0; u < len; u++)
        if (p[u] > bottom && (u + 1 == len || p[u] > p[u + 1])) {
          P prev = p;
          prev[u]--;
          pred.emplace_back(ids.at(prev), i);
        }
    }
  }
  int lookup(P p, int supply) const {
    for (auto &v : p)
      v = max(0, int(v) + depth - supply);
    return ids.at(p);
  }
  vector<int> partners(const Words &left, bool direct) const {
    vector<int> result;
    for (const P &p : left.words) {
      P other{};
      for (int j = 0; j < len; j++) {
        other[j] = depth;
        if (!direct) {
          for (int x : p)
            if (x + j + 1 > left.depth)
              other[j]--;
        } else {
          // Independently try all values against the two-index test.
          for (int i = 0; i < width; i++)
            if (p[i] + j + 1 > left.depth)
              while (other[j] + i + 1 > depth)
                --other[j];
        }
      }
      result.push_back(other[len - 1] < bottom ? -1 : ids.at(other));
    }
    return result;
  }
};
struct Quotes {
  Words a, b;
  int rows, cols;
  vector<int> cost;
  Quotes(int n)
      : a(n, cap), b(n, cap - 1), rows(a.words.size()), cols(b.words.size()),
        cost(size_t(rows) * cols, inf) {}
  void gather(const Graph &g, const Paths &paths, int n) {
    vector<int> first(rows, inf), second(cols, inf);
    for (size_t i = 0; i < g.size(); i++) {
      if (!g[i].root || g[i].load != n)
        continue;
      vector<int> x, y;
      for (auto &p : paths[i]) {
        int u = a.lookup(p.p, cap);
        if (first[u] == inf)
          x.push_back(u);
        first[u] = min(first[u], p.t);
        if (p.p[0] < cap) {
          int v = b.lookup(p.p, cap - 1);
          if (second[v] == inf)
            y.push_back(v);
          second[v] = min(second[v], p.t);
        }
      }
      for (int u : x) {
        int *r = cost.data() + u * cols;
        for (int v : y)
          r[v] = min(r[v], first[u] + second[v]);
      }
      for (int u : x)
        first[u] = inf;
      for (int v : y)
        second[v] = inf;
    }
  }
  // Both coordinates are in lexicographic order. Lowering one
  // entry visits a predecessor with a smaller index. Hence these
  // two sweeps reach every coordinatewise cheaper pair of words.
  vector<int> minima() const {
    auto best = cost;
    for (auto [lo, hi] : a.pred)
      for (int j = 0; j < cols; j++)
        best[hi * cols + j] = min(best[hi * cols + j], best[lo * cols + j]);
    for (int i = 0; i < rows; i++)
      for (auto [lo, hi] : b.pred)
        best[i * cols + hi] = min(best[i * cols + hi], best[i * cols + lo]);
    return best;
  }
  int match(const Quotes &left, const vector<int> &best, int part,
            bool direct) const {
    auto x = a.partners(left.a, direct), y = b.partners(left.b, direct);
    for (int u = 0; u < left.rows; u++)
      if (x[u] >= 0)
        for (int v = 0; v < left.cols; v++)
          if (y[v] >= 0) {
            int d = left.cost[u * left.cols + v], e = best[x[u] * cols + y[v]];
            part = min(part, d + e + 1);
          }
    return part;
  }
};
void price(const Graph &g, const Paths &paths) {
  long long total = 0;
  for (auto &v : paths)
    total += v.size();
  cerr << "retained offers " << total << endl;
  int count = (cap - 1) / 2;
  vector<int> bills(count, inf);
  // The existing small-table audit uses all pairs of active words.
  // For eight or more entries, reverse the roles of the sides instead. Build
  // prefix minima on the smaller load and scan every price on the
  // larger load, computing conflicts directly in the opposite direction.
  const bool reverse_test = audit && width >= 8;
  vector<int> reverse_bills(count, inf);
  vector<vector<int>> small;
  vector<Quotes> saved;
  saved.reserve(count);
  for (int m = 1; m <= cap - 2; m++) {
    saved.emplace_back(m);
    auto &right = saved.back();
    right.gather(g, paths, m);
    auto best = right.minima();
    if (reverse_test && m <= count)
      small.push_back(best);
    for (int n = 1; n <= m && m + n < cap; n++) {
      bills[n - 1] = right.match(saved[n - 1], best, bills[n - 1], false);
      if (reverse_test)
        reverse_bills[n - 1] =
            saved[n - 1].match(right, small[n - 1], reverse_bills[n - 1], true);
    }
    if (m > count)
      saved.pop_back();
  }
  for (int n = 1; n <= count; n++)
    cout << "load " << n << " "
         << (bills[n - 1] == inf ? "unreachable" : to_string(bills[n - 1]))
         << endl;
  int floor = *min_element(bills.begin(), bills.end());
  if (audit) {
    check_paths(g, paths);
    if (reverse_test)
      require(reverse_bills == bills, "reverse conflict table disagrees");
    else
      check_pairs(g, paths, bills);
    cerr << "checked cards, offers and conflicts" << endl;
  }
  cout << "lower " << (floor == inf ? "unreachable" : to_string(floor)) << endl;
}
int read_int(const char *arg, int lower, int upper) {
  size_t used;
  int n = stoi(arg, &used);
  if (used != string(arg).size() || n < lower || n > upper)
    throw invalid_argument("argument out of range");
  return n;
}
int main(int argc, char **argv) try {
  bool control = argc == 5 && string(argv[4]) == "--audit-refined";
  bool detail = argc == 5 && string(argv[4]) == "--audit-ten";
  bool chained = argc == 5 && string(argv[4]) == "--audit-chained";
  audit = chained || detail || control || (argc == 5 && string(argv[4]) == "--audit");
  if (argc != 4 && !audit)
    throw invalid_argument("expected height (2..6), slots (4..16), width "
                           "(1..min(9,slots-1)) [--audit | --audit-refined] or 6 16 10 --audit-ten"
                           " or 6 17 8 --audit or 6 17 9 --audit-refined or --audit-chained");
  int height = read_int(argv[1], 2, 6);
  cap = read_int(argv[2], 4, absolute_max);
  width = read_int(argv[3], 1, min(detail ? max_width : 9, cap - 1));
  if (chained && !(height == 6 && cap == 17 && width == 9))
    throw invalid_argument("--audit-chained requires 6 17 9");
  if (cap == 17 && !(height == 6 && ((width == 8 && argc == 5 && string(argv[4]) == "--audit") ||
                                     (width == 9 && (control || chained)))))
    throw invalid_argument("stock 17 requires 6 17 8 --audit or 6 17 9 --audit-refined or --audit-chained");
  if (detail && !(height == 6 && cap == 16 && width == 10))
    throw invalid_argument("--audit-ten requires 6 16 10");
  if (control && !(height == 6 && ((cap == 15 && width == 8) ||
                                  ((cap == 16 || cap == 17) && width == 9))))
    throw invalid_argument("--audit-refined requires 6 15 8, 6 16 9 or 6 17 9");
  refined = chained || detail || control || (cap == 15 && width == 9);
  Graph g{{0, 0, {1}}, {1, 1, {0}}};
  for (int h = 1; h < height; h++)
    if (chained && h == 5)
      g = combine<true, 17>(g, 5, h);
    else if (cap == 17)
      g = combine<false, 17>(g, h == 5 ? 5 : 2, h);
    else if (detail && h == 5)
      g = combine<true>(g, 5, h);
    else
      g = combine<false>(g, cap >= 13 ? (h == 5 ? 5 : 2) : (h == 5 ? 7 : 4), h);
  price(g, offers(g));
  return 0;
} catch (const exception &e) {
  cerr << e.what() << endl;
  return 1;
}
