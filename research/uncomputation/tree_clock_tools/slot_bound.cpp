#include <algorithm>
#include <array>
#include <cstdint>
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
constexpr int max_stock = 14, max_width = 7;
int cap, width;
bool audit;
void require(bool pass, const char *reason) {
  if (!pass)
    throw logic_error(reason);
}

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
  using Key = array<unsigned short, 19>;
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
      refine(16, 0, 10, 1);
      if (cap >= 13) {
        refine(17, 0, 9, 1);
        refine(18, 0, 11, 1);
      }
    }
    if (h == 5 && cap >= 9) {
      refine(16, 9, 6, 3);
      if (cap >= 13) {
        refine(17, 10, 7, 3);
        refine(18, 11, 8, 4);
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
bool dom(const P &a, const P &b) {
  for (int i = 0; i < width && a[i]; i++)
    if (a[i] > b[i])
      return false;
  return true;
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
  paths[0].push_back({{}, 0});
  vector<pair<int, P>> layer{{0, {}}};
  int t = 0;
  while (!layer.empty()) {
    vector<pair<int, P>> later;
    for (auto &[i, p] : layer) {
      if (none_of(paths[i].begin(), paths[i].end(),
                  [&](auto &z) { return z.p == p; }))
        continue;
      for (int j : g[i].edge) {
        int n = g[j].load;
        if (!n)
          continue; // a return to empty costs more than starting over
        P q = p;
        if (n < g[i].load) {
          if (n < width)
            q[n] = 0;
        } else
          for (int k = 0; k < min(n, width); k++)
            q[k] = max<int>(q[k], n);
        // Peaks below this floor clip to zero on both trips. Taking
        // a future maximum commutes with applying this floor now.
        for (int k = 0; k < min(n, width); k++)
          q[k] = max<int>(q[k], cap - 1 - width);
        auto &v = paths[j];
        if (any_of(v.begin(), v.end(), [&](auto &x) { return dom(x.p, q); }))
          continue;
        v.erase(remove_if(v.begin(), v.end(),
                          [&](auto &x) { return x.t == t + 1 && dom(q, x.p); }),
                v.end());
        v.push_back({q, t + 1});
        later.emplace_back(j, q);
      }
    }
    t++;
    layer.swap(later);
  }
  return paths;
}
// All decreasing clipped words in lexicographic order. A predecessor
// is obtained by lowering one entry while preserving that order.
struct Words {
  vector<P> words;
  vector<pair<int, int>> edges;
  vector<int> partner;
  vector<int> index;
  int code(P p, int offset = 0) const {
    int x = 0;
    for (int i = 0; i < width; i++)
      x = x * 8 + max(0, p[i] - offset);
    return x;
  }
  void append(P p, int i, int top) {
    if (i == width) {
      index[code(p)] = words.size();
      words.push_back(p);
      return;
    }
    for (int j = 0; j <= top; j++) {
      p[i] = j;
      append(p, i + 1, j);
    }
  }
  Words() : index(1 << (3 * width), -1) {
    append({}, 0, width);
    for (int i = 0; i < (int)words.size(); i++) {
      auto p = words[i];
      P other{};
      for (int k = 0; k < width; k++) {
        if (p[k] && (k + 1 == width || p[k] > p[k + 1])) {
          P prev = p;
          prev[k]--;
          edges.emplace_back(lookup(prev), i);
        }
        // At level k+1 of the opposite branch, count how many levels
        // of this one can conflict. This gives the largest legal peak.
        other[k] = width;
        for (int u : p)
          if (u + k + 1 > width)
            other[k]--;
      }
      partner.push_back(lookup(other));
    }
  }
  int lookup(P p, int offset = 0) const {
    int i = index.at(code(p, offset));
    if (i < 0)
      throw logic_error("invalid word");
    return i;
  }
};
constexpr int inf = numeric_limits<int>::max() / 4;

// Verify a covering family without replaying the queue. One byte per
// level. With all entries below 128, adding 128 to each byte before
// subtraction makes its high bit exactly the >= comparison. There
// can be neither carry nor borrow between bytes.
void check_paths(const Graph &g, const Paths &paths) {
  constexpr uint64_t high = 0x8080808080808080ULL;
  auto pack = [](const P &p) {
    uint64_t v = 0;
    for (int x : p)
      v = (v << 8) + x;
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
        require(k < min(width, g[i].load) ? a >= g[i].load && a <= cap : a == 0,
                "invalid peak");
      }
      rows[i].emplace_back(x.t, pack(x.p));
    }
  for (size_t i = 0; i < g.size(); i++)
    for (int j : g[i].edge) {
      int n = g[j].load;
      for (const auto &x : paths[i]) {
        P goal{};
        for (int u = 0; u < min(n, width); u++)
          goal[u] = max({int(x.p[u]), n, cap - 1 - width});
        uint64_t limit = high + pack(goal);
        const auto &r = rows[j];
        require(any_of(r.begin(), r.end(),
                       [&](const auto &y) {
                         return y.first <= x.t + 1 &&
                                ((limit - y.second) & high) == high;
                       }),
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
void price(const Graph &g, const Paths &paths) {
  Words w;
  int count = w.words.size();
  vector<vector<int>> cost(cap, vector<int>(count * count, inf));
  vector<int> a(count, inf), b(count, inf);
  long long total = 0;
  for (size_t i = 0; i < g.size(); i++) {
    total += paths[i].size();
    int n = g[i].load;
    if (!g[i].root || n > cap - 2)
      continue;
    // A fast trip in each direction only counts if BOTH end on
    // this card. Collapse equal ticket pairs across cards afterwards.
    vector<int> out, back;
    for (auto &x : paths[i]) {
      int u = w.lookup(x.p, cap - width);
      if (a[u] == inf) {
        a[u] = x.t;
        out.push_back(u);
      }
      if (x.p[0] < cap) {
        int v = w.lookup(x.p, cap - 1 - width);
        if (b[v] == inf) {
          b[v] = x.t;
          back.push_back(v);
        }
      }
    }
    for (int u : out)
      for (int v : back) {
        auto &p = cost[n][u * count + v];
        p = min(p, a[u] + b[v]);
      }
    for (int u : out)
      a[u] = inf;
    for (int v : back)
      b[v] = inf;
  }
  cerr << "retained offers " << total << endl;
  // Two independent prefix minima on the partial order of words,
  // one for each trip. Each row keeps the same final load.
  auto best = cost;
  for (auto &row : best) {
    for (auto [lo, hi] : w.edges)
      for (int k = 0; k < count; k++) {
        int &p = row[hi * count + k];
        p = min(p, row[lo * count + k]);
      }
    for (int k = 0; k < count; k++)
      for (auto [lo, hi] : w.edges) {
        int &p = row[k * count + hi];
        p = min(p, row[k * count + lo]);
      }
  }
  int floor = inf;
  vector<int> bills;
  for (int n = 1; 2 * n < cap; n++) {
    int part = inf;
    for (int i = 0; i < count; i++)
      for (int j = 0; j < count; j++) {
        int d = cost[n][i * count + j];
        if (d == inf)
          continue;
        int v = w.partner[i] * count + w.partner[j];
        for (int m = n; m + n < cap; m++)
          part = min(part, 1 + d + best[m][v]);
      }
    cout << "load " << n << " "
         << (part == inf ? "unreachable" : to_string(part)) << "\n";
    bills.push_back(part);
    floor = min(floor, part);
  }
  if (audit) {
    check_paths(g, paths);
    check_pairs(g, paths, bills);
    cerr << "checked cards, offers and conflicts" << endl;
  }
  cout << "lower " << (floor == inf ? "unreachable" : to_string(floor)) << "\n";
}
int read_int(const char *arg, int lower, int upper) {
  size_t used;
  int n = stoi(arg, &used);
  if (used != string(arg).size() || n < lower || n > upper)
    throw invalid_argument("argument out of range");
  return n;
}
int main(int argc, char **argv) try {
  audit = argc == 5 && string(argv[4]) == "--audit";
  if (argc != 4 && !audit)
    throw invalid_argument("expected height (2..6), slots (4..14), width "
                           "(1..min(7,slots-1)) [--audit]");
  int height = read_int(argv[1], 2, 6);
  cap = read_int(argv[2], 4, max_stock);
  width = read_int(argv[3], 1, min(max_width, cap - 1));
  Graph g{{0, 0, {1}}, {1, 1, {0}}};
  for (int h = 1; h < height; h++)
    g = combine(g, cap >= 13 ? (h == 5 ? 5 : 2) : (h == 5 ? 7 : 4), h);
  price(g, offers(g));
  return 0;
} catch (const exception &e) {
  cerr << e.what() << endl;
  return 1;
}
