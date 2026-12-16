// Search in order of time, keeping the lowest price at each board.
// This is the opposite order from the per-budget searches in pm4.cpp.
namespace {
constexpr int capacity = 31;
int stock;
} // namespace
#include "orbits.hpp"
#include <climits>
#include <cstdio>
namespace {
struct Graph {
  // Arrange all arcs leaving u in [start[u], start[u+1]).
  // A lift is always legal. Only free lifts can be reversed.
  vector<Id> start, edge;
  vector<uint8_t> label;
  static constexpr Id fee = 1u << 31;
  Graph(int h, int s) {
    Id base[capacity + 2] = {};
    for (int i = 0; i <= s; i++) {
      check(N(base[i]) + count_at[h][i] < fee);
      base[i + 1] = base[i] + count_at[h][i];
    }
    Id n = base[s + 1];
    check(n < fee);
    label.resize(n);
    start.resize(n + 1);
    for (int i = 0; i <= s; i++)
      boards(h, i, [&](Id j, const Shape &x) {
        Id u = base[i] + j;
        label[u] = i + 32 * x.top;
        Down d = lifts(h, i, x);
        check(d.len == unsigned(i));
        start[u + 1] += i;
        for (int k = 0; k < i; k++) {
          check(d.to[k] < count_at[h][i - 1]);
          if (!(d.mask >> k & 1))
            start[base[i - 1] + d.to[k] + 1]++;
        }
      });
    N m = 0;
    for (auto &x : start) {
      m += x;
      check(m <= UINT32_MAX);
      x = m;
    }
    edge.resize(m);
    for (int i = 1; i <= s; i++)
      boards(h, i, [&](Id j, const Shape &x) {
        Id u = base[i] + j;
        Down d = lifts(h, i, x);
        for (int k = 0; k < i; k++) {
          Id v = base[i - 1] + d.to[k];
          bool paid = d.mask >> k & 1;
          edge[start[u]++] = v | (paid ? fee : 0);
          if (!paid)
            edge[start[v]++] = u;
        }
      });
    for (Id i = n; i > 0; i--)
      start[i] = start[i - 1];
    start[0] = 0;
    cerr << n << " vertices, " << m << " arcs" << endl;
  }
  void run(int h, int s, int budget, int back, int cut) {
    Id n = label.size();
    bool loop = back > 0;
    check(!loop || n < fee / 2);
    Id states = loop ? 2 * n : n;
    constexpr int inf = INT_MAX;
    vector<vector<int>> best(budget + 1, vector<int>(s + 1, inf));
    vector<Id> edits(budget + 1), added(budget + 1), now{0}, next;
    vector<uint8_t> cost(states, 255), pending(states, 255);
    pending[0] = 0;
    // Each arc changes the parity of load + phase. Hence no edge joins
    // boards in the same time layer. Each pending entry is final
    // before that layer starts, even if another proposal lowered it.

    for (int t = 0; !now.empty(); t++) {
      for (Id u : now) {
        int e = pending[u];
        pending[u] = 255;
        check(e < cost[u]);
        cost[u] = e;
        edits[e]++;
        bool returning = u >= n;
        Id w = returning ? u - n : u;
        auto send = [&](Id v, int b) {
          if (b <= budget && b < cost[v] && b < pending[v]) {
            if (pending[v] == 255)
              next.push_back(v);
            pending[v] = b;
          }
        };
        // For an out-and-back walk insert one distinguished free
        // crossing at the root visit. Pay one tick for that arc
        // here and subtract it when reporting the round trip.
        if (loop) {
          if (u == n)
            best[e][0] = min(best[e][0], t - 1);
          if (!returning && label[w] > 32 && label[w] - 32 <= cut)
            send(w + n, e);
        } else if (label[w] > 32) {
          int a = label[w] - 32;
          best[e][a] = min(best[e][a], t);
        }
        for (Id j = start[w]; j < start[w + 1]; j++) {
          Id v = edge[j] & ~fee;
          if (returning && (label[v] & 31) > back)
            continue;
          send(returning ? v + n : v, e + (edge[j] >> 31));
        }
      }
      now.clear();
      now.swap(next);
    }
    auto fmt = [](int x) { return x == inf ? string("-") : to_string(x); };
    if (loop) {
      int t = inf;
      for (int e = 0; e <= budget; e++) {
        t = min(t, best[e][0]);
        printf("e=%d M=%s\n", e, fmt(t).c_str());
      }
      return;
    }
    printf("H=%d S=%d boards=%u\n", h, s, n);
    Id seen = 0;
    // edits[e] counts strict time improvements at budget e.
    // Availability (even at a later tick) uses the FINAL least cost.
    for (auto e : cost)
      if (e <= budget)
        added[e]++;
    for (int e = 0; e <= budget; e++) {
      seen += added[e];
      auto &a = best[e];
      for (int i = 1; i <= s; i++) {
        if (e)
          a[i] = min(a[i], best[e - 1][i]);
        a[i] = min(a[i], a[i - 1]);
      }
      printf("e=%d reach=%s clean=%s changed=%u reached=%u\n", e,
             fmt(a[s]).c_str(), fmt(a[1]).c_str(), edits[e], seen);
      printf("  reachk e=%d:", e);
      for (int i = 1; i <= s; i++)
        printf(" %s", fmt(a[i]).c_str());
      puts("");
    }
  }
};
} // namespace
int main(int argc, char **argv) {
  if (argc != 4 && argc != 6)
    return 2;
  int h = stoi(argv[1]);
  stock = stoi(argv[2]);
  int e = stoi(argv[3]);
  int back = argc == 6 ? stoi(argv[4]) : 0, cut = argc == 6 ? stoi(argv[5]) : 0;
  if (argc == 6 && (cut <= 0 || cut > back || back > stock || h > 5 ||
                    (h == 5 && stock > 8)))
    return 2;
  if (h < 2 || h > 6 || stock < h + 2 ||
      stock > (h == 6   ? 9
               : h == 5 ? 12
                        : min(31, (2 << h) - 1)) ||
      e < 0 || e > 33)
    return 2;
  build(h);
  Graph(h, stock).run(h, stock, e, back, cut);
}
