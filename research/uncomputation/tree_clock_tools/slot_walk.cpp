// Index unordered height-four pairs by the smaller ID, skipping impossible
// loads. Search for an upper witness with specified pauses. No hypothesis about
// these pauses enters the independent lower bound in slot_bound.cpp.
#include <algorithm>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U = uint64_t;
int load(U a) { return __builtin_popcountll(a); }
int small[1 << 15];
U canon(int h, U b) {
  if (!b || !h)
    return b;
  if (h == 3)
    return small[b];
  int n = (1 << h) - 1;
  U x = canon(h - 1, (b >> 1) & ((1ULL << n) - 1)),
    y = canon(h - 1, b >> (1 + n));
  return (b & 1) | (min(x, y) << 1) | (max(x, y) << (n + 1));
}
U deps[63];
void init(int h, int r) {
  if (!h)
    return;
  int i = r + 1, j = r + (1 << h);
  deps[r] = (1ULL << i) | (1ULL << j);
  init(h - 1, i);
  init(h - 1, j);
}
vector<U> nodes;
int len[16];
vector<vector<int>> adj;
vector<int> off[2];
int size5;
struct C {
  int b, i, j;
  int id() const { return off[b][i] + j - i; }
};
C dec(int id) {
  int b = id >= off[1][0];
  int i = upper_bound(off[b].begin(), off[b].end(), id) - off[b].begin() - 1;
  return {b, i, id - off[b][i] + i};
}
U value(C c) { return U(c.b) | (nodes[c.i] << 1) | (nodes[c.j] << 32); }
int mass(C c) { return c.b + load(nodes[c.i]) + load(nodes[c.j]); }
int idx(int b, int i, int j) {
  if (i > j)
    swap(i, j);
  return off[b][i] + j - i;
}
template <class F> void edges(C c, int s, F f) {
  auto [b, i, j] = c;
  int n = mass(c);
  bool full = n >= s;
  if ((nodes[i] & nodes[j] & 1) && (!full || b))
    f(idx(!b, i, j));
  for (int k : adj[i]) {
    if (full && k > i)
      break;
    f(idx(b, k, j));
  }
  if (i != j)
    for (int k : adj[j]) {
      if (full && k > j)
        break;
      f(idx(b, k, i));
    }
}
unordered_map<U, int> ids;
// Enumerate the exact height-four shapes in order of load. Equal
// subtrees can be exchanged. Neighbours are sorted so a full board
// can stop at the first larger ID (all edges change load by one).
void make(int stock) {
  for (int b = 0; b < 32768; b++) {
    int x = canon(2, (b >> 1) & 127), y = canon(2, b >> 8);
    small[b] = (b & 1) | (min(x, y) << 1) | (max(x, y) << 8);
  }
  init(4, 0);

  for (int s = 0; s <= stock; s++) {
    for (int i = 0; i < 32768; i++)
      if (i == small[i] && load(i) <= s)
        for (int j = i; j < 32768; j++)
          if (j == small[j]) {
            int b = s - load(i) - load(j);
            if (b < 0 || b > 1)
              continue;
            U v = b + (U(i) << 1) + (U(j) << 16);
            ids[v] = nodes.size();
            nodes.push_back(v);
          }
    len[s] = nodes.size();
  }
  adj.resize(nodes.size());
  for (int i = 0; i < (int)nodes.size(); i++) {
    U b = nodes[i];
    for (int k = 0; k < 31; k++)
      if ((b & deps[k]) == deps[k]) {
        U y = canon(4, b ^ (1ULL << k));
        if (load(y) <= stock)
          adj[i].push_back(ids.at(y));
      }
    sort(adj[i].begin(), adj[i].end());
    adj[i].erase(unique(adj[i].begin(), adj[i].end()), adj[i].end());
  }
  for (int b = 0; b <= 1; b++)
    for (int i = 0; 2 * load(nodes[i]) + b <= stock; i++) {
      off[b].push_back(size5);
      size5 += len[stock - b - load(nodes[i])] - i;
    }
  cerr << "size " << size5 << " " << nodes.size() << endl;
}
using D = vector<short>;
constexpr int INF = 30000;
// Distances from empty, or from all eligible pauses at their old prices.
// Increasing buckets allow unequal starting times without assuming
// a shortest prefix makes the same moves on the way back.
D reach(int s, const D *src = nullptr, int cut = 0) {
  D d(size5, INF);
  vector<vector<int>> q(1024);
  if (!src) {
    d[0] = 0;
    q[0].push_back(0);
  } else
    for (int b = 0; b < 2; b++)
      for (int i = 0; 2 * load(nodes[i]) + b <= cut; i++)
        for (int j = i; j < len[cut - b - load(nodes[i])]; j++) {
          int id = idx(b, i, j);
          if ((*src)[id] < INF) {
            d[id] = (*src)[id];
            q.at(d[id]).push_back(id);
          }
        }
  long long count = 0;
  for (int t = 0; t < 1023; t++) {
    if (q[t].empty())
      continue;
    if (q[t].size() > 30000)
      sort(q[t].begin(), q[t].end());
    for (int id : q[t]) {
      if (d[id] != t)
        continue;
      count++;
      edges(dec(id), s, [&](int v) {
        if (d[v] > t + 1) {
          d[v] = t + 1;
          q[t + 1].push_back(v);
        }
      });
    }
    vector<int>().swap(q[t]);
  }
  if (!q.back().empty())
    throw overflow_error("more distance buckets required");
  cerr << "done " << s << " " << count << " " << d[idx(1, 0, 0)] << " cpu "
       << clock() / CLOCKS_PER_SEC << endl;
  return d;
}

int number[63];
void assign_heap(int h, int i, int root) {
  number[i] = root;
  if (h) {
    assign_heap(h - 1, i + 1, 2 * root + 1);
    assign_heap(h - 1, i + (1 << h), 2 * root + 2);
  }
}
int code(U w) {
  return idx(w & 1, ids.at(canon(4, (w >> 1) & 0x7fffffff)),
             ids.at(canon(4, w >> 32)));
}
// Recover actual numbered moves, never just a path of equivalence
// classes. Stop at a pause only when its prefix pays the whole price.
vector<int> undo(U &w, const D &d, int budget, const D *prefix = nullptr,
                 int cut = 3) {
  vector<int> v;
  int t = d[code(w)];
  if (t >= INF)
    throw logic_error("unreachable");
  while (t > 0 && !(prefix && load(w) <= cut && t == (*prefix)[code(w)])) {
    bool found = false;
    for (int i = 0; i < 63; i++) {
      if ((w & deps[i]) != deps[i])
        continue;
      U u = w ^ (1ULL << i);
      if (load(u) > budget || d[code(u)] != t - 1)
        continue;
      v.push_back(number[i]);
      w = u;
      t--;
      found = true;
      break;
    }
    if (!found)
      throw logic_error("lost predecessor");
  }
  return v;
}
pair<int, int> cheapest(int n, const D &a, const D &b) {
  pair<int, int> best = {INF, -1};
  for (int i = 0; 2 * load(nodes[i]) < n; i++) {
    int m = n - 1 - load(nodes[i]);
    for (int j = max(i, m ? len[m - 1] : 0); j < len[m]; j++) {
      int id = idx(1, i, j);
      best = min(best, make_pair(int(a[id] + b[id]), id));
    }
  }
  if (best.second < 0)
    throw logic_error("no match");
  return best;
}
void emit(int stock, int expected, const vector<vector<int>> &turns) {
  // Final replay works on the ungrouped 127 nodes of the whole tree.
  bool occupied[127] = {};
  int down = 0, steps = 0;
  for (const auto &turn : turns) {
    for (int v : turn) {
      if (v < 0 || v >= 127 ||
          (v < 63 && (!occupied[2 * v + 1] || !occupied[2 * v + 2])))
        throw logic_error("missing child");
      occupied[v] = !occupied[v];
      down += occupied[v] ? 1 : -1;
      if (down > stock)
        throw logic_error("too many pennies");
      steps++;
      cout << v << " ";
    }
    cout << "\n";
  }
  if (down != 1 || !occupied[0] || steps != expected)
    throw logic_error("bad finish");
  cerr << steps << " moves, root alone" << endl;
}

// Four height-three trees. Lift q leaves temporarily to make room.
// Each parent is present whenever we need to lift or replace it.
vector<int> four_trees(int supply) {
  vector<int> result;
  for (int root = 7; root <= 10; ++root, --supply) {
    int q = max(0, 15 - supply);
    int place[15] = {root};
    for (int i = 1; i < 15; ++i)
      place[i] = 2 * place[(i - 1) / 2] + 2 - i % 2;
    vector<int> before{7, 8, 9, 10, 11, 12, 13, 14, 5, 6};
    for (int i = 0; i < q; ++i)
      before.push_back(11 + i);
    before.insert(before.end(), {3, 4, 1, 2});
    for (int i : before)
      result.push_back(place[i]);
    result.push_back(root);
    for (auto i = before.rbegin(); i != before.rend(); ++i)
      result.push_back(place[*i]);
  }
  return result;
}
// Keep both four-tree openings and let the left hold either, both
// or neither of 3 and 4 at the meeting. See four_roots.md.
void compare_loads(int left, const D &out, const D &back) {
  int fixed = four_trees(16).size() + four_trees(15).size() +
              2 * (10 - left) + 1;
  for (int right = 1; left + right <= 15; ++right) {
    auto [cost, id] = cheapest(right, out, back);
    if (out[id] >= INF || back[id] >= INF)
      throw logic_error("no common right endpoint");
    cerr << "left " << left << " right " << right << " cost " << fixed + cost
         << " " << out[id] << " " << back[id] << endl;
  }
}
void four_roots(int stock, bool compare) {
  // After four small trees the right gets r places. The shift
  // needs three free places and then keeps one more on the left.
  int r = stock - 4;
  make(r);
  D out = reach(r), back = reach(r - 1);
  D end = reach(r - 1, &out, r - 3), home = reach(r - 2, &back, r - 4);
  if (compare) {
    compare_loads(5, end, home);
    for (int i : {6, 7}) {
      D there = reach(stock - i, &out, r - 3);
      D again = reach(stock - i - 1, &back, r - 4);
      compare_loads(i, there, again);
    }
  }
  auto [cost, id] = cheapest(r - 2, end, home);
  fill(deps, deps + 63, 0);
  init(5, 0);
  assign_heap(5, 0, 2);
  U w = value(dec(id)), z = w;
  auto r2 = undo(w, end, r - 1, &out, r - 3), r1 = undo(w, out, r);
  auto rb2 = undo(z, home, r - 2, &back, r - 4), rb1 = undo(z, back, r - 1);
  if (w || z)
    throw logic_error("right not clean");
  auto left = four_trees(stock), last = four_trees(stock - 1);
  for (auto v : {&r1, &r2, &last})
    reverse(v->begin(), v->end());
  vector<int> shift{3, 4, 1, 4, 3};
  emit(stock, left.size() + last.size() + cost + 11,
       {left, r1, shift, r2, {0}, rb2, shift, rb1, last});
}
int main(int argc, char **argv) {
  if (argc == 2 && (string(argv[1]) == "15" || string(argv[1]) == "16")) {
    four_roots(stoi(argv[1]), false);
    return 0;
  }
  if (argc == 3 && string(argv[1]) == "16" && string(argv[2]) == "--compare") {
    four_roots(16, true);
    return 0;
  }
  if (argc > 2 ||
      (argc == 2 && string(argv[1]) != "13" && string(argv[1]) != "14")) {
    cerr << "expected 13 to 16 places" << endl;
    return 2;
  }
  int stock = argc == 1 ? 13 : stoi(argv[1]);
  make(stock);
  // R pauses leaving eleven free. L pauses with four down, then
  // R leaves eight free. Finish L with five, then R with all but
  // the last place. Each homeward allowance is one smaller.
  int first = stock - 11, second = stock - 8;
  D out = reach(stock), back = reach(stock - 1);
  D out11 = reach(11), back10 = reach(10);
  D mid = reach(stock - 4, &out, first),
    midBack = reach(stock - 5, &back, first);
  D leftOut = reach(8, &out11, 4), leftBack = reach(7, &back10, 4);
  D rightOut = reach(stock - 5, &mid, second);
  D rightBack = reach(stock - 6, &midBack, second);
  auto left = cheapest(5, leftOut, leftBack),
       right = cheapest(stock - 6, rightOut, rightBack);
  fill(deps, deps + 63, 0);
  init(5, 0);
  U w = value(dec(left.second)), z = w;
  assign_heap(5, 0, 1);
  auto l2 = undo(w, leftOut, 8, &out11, 4), l1 = undo(w, out11, 11);
  auto lb2 = undo(z, leftBack, 7, &back10, 4), lb1 = undo(z, back10, 10);
  if (w || z)
    throw logic_error("left not clean");
  w = z = value(dec(right.second));
  assign_heap(5, 0, 2);
  auto r3 = undo(w, rightOut, stock - 5, &mid, second),
       r2 = undo(w, mid, stock - 4, &out, first), r1 = undo(w, out, stock);
  auto rb3 = undo(z, rightBack, stock - 6, &midBack, second),
       rb2 = undo(z, midBack, stock - 5, &back, first),
       rb1 = undo(z, back, stock - 1);
  if (w || z)
    throw logic_error("right not clean");
  for (auto v : {&r1, &l1, &r2, &l2, &r3})
    reverse(v->begin(), v->end());
  vector<int> root{0};
  emit(stock, left.first + right.first + 1,
       {r1, l1, r2, l2, r3, root, rb3, lb2, rb2, lb1, rb1});
}
