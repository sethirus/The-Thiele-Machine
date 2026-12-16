// Exhaust the complete tree up to swapping siblings. A paid move
// connects two components of the free graph. Enumerate those links only
// from the component containing the empty board.
namespace {
constexpr int capacity = 9, stock = capacity;
}
#include "orbits.hpp"

namespace {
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
