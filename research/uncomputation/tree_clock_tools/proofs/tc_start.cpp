// Least moves for the reversible pebble game on a complete binary tree, by
// breadth-first search over boards up to swapping the two children of any node.
//
//   tree_clock H S        heights up to 6, S slots, no marks
//   tree_clock H S reach  also print one least play to the root (or: clean)
//
// Prints the least moves to first hold the root (reach) and to hold the root
// alone (clean), the boards visited, the widest layer, the least moves to hold
// both children of the root (ready), and for each c the least moves to hold
// the root among at most c pennies (reach_at_most).  Leaves move freely; any
// other node moves while both its children are held; a placement needs a free
// slot.  Preorder numbering keeps every subtree in a contiguous block of bits:
// the root of a height-h subtree at bit r has its children at r+1 and r+2^h.
// Swapping two whole child subtrees carries legal moves to legal moves and fixes
// the empty start and both goals, so one board per symmetry class is enough;
// the distances are exact.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Board = unsigned __int128;

static int H, S, NODES;
static std::vector<Board> needs;
static std::vector<std::vector<uint64_t>> tables;  // canonical forms for heights <= 3

static inline Board bit(int n) { return Board(1) << n; }
static inline int popcount(Board b) {
    return __builtin_popcountll((uint64_t)b) + __builtin_popcountll((uint64_t)(b >> 64));
}

static Board canonical(int h, Board b) {
    if (!b || !h) return b;
    if (h < (int)tables.size()) return tables[h][(uint64_t)b];
    int width = (1 << h) - 1;
    Board mask = (Board(1) << width) - 1;
    Board left = canonical(h - 1, (b >> 1) & mask);
    Board right = canonical(h - 1, (b >> (width + 1)) & mask);
    if (left > right) std::swap(left, right);
    return (b & 1) | (left << 1) | (right << (width + 1));
}

static void branches(int h, int root) {
    if (!h) return;
    int left = root + 1, right = root + (1 << h);
    needs[root] = bit(left) | bit(right);
    branches(h - 1, left);
    branches(h - 1, right);
}

// Moves are their own inverses and the symmetry acts by automorphisms, so the
// graph of board classes is undirected: every neighbour of a board at distance
// d lies at distance d-1, d or d+1.  Keeping only the last two layers (sorted)
// is therefore enough for an exact breadth-first search.
// Name a preorder bit by its path from the root: "" for the root, then L/R.
static std::string label(int h, int r, int n) {
    if (n == r) return "*";
    int right = r + (1 << h);
    if (n < right) return "L" + (n == r + 1 ? std::string() : label(h - 1, r + 1, n));
    return "R" + (n == right ? std::string() : label(h - 1, right, n));
}

static bool member(const std::vector<Board> &v, Board b) {
    return std::binary_search(v.begin(), v.end(), b);
}

int main(int argc, char **argv) {
    if (argc < 3) { std::cerr << "usage: tree_clock H S [reach|clean]\n"; return 1; }
    std::string want = (argc >= 4 && std::string(argv[3])!="x") ? argv[3] : "";
    H = std::stoi(argv[1]); S = std::stoi(argv[2]);
    if (H < 1 || H > 6 || S < 1) return 2;
    NODES = (1 << (H + 1)) - 1;
    needs.assign(NODES, 0);
    branches(H, 0);
    tables.push_back({0, 1});
    for (int d = 1; d <= std::min(3, H); ++d) {
        std::vector<uint64_t> t(uint64_t(1) << ((1 << (d + 1)) - 1));
        for (uint64_t b = 0; b < t.size(); ++b) t[b] = (uint64_t)canonical(d, b);
        tables.push_back(std::move(t));
    }
    std::vector<Board> prev, front{argc>=5? canonical(H, Board(1)<<std::stoi(argv[4])) : Board(0)}, next;
    std::vector<std::vector<Board>> layers;  // kept only when a play is wanted
    long reach = -1, clean = -1, total = 0, widest = 0;
    std::vector<long> reach_with(S + 1, -1);
    long ready = -1;  // least moves to hold both children of the root  // least moves to hold the root among c pennies
    for (long depth = 0; !front.empty(); ++depth) {
        if (!want.empty()) layers.push_back(front);
        total += front.size();
        widest = std::max<long>(widest, front.size());
        if (ready < 0)
            for (Board b : front) if ((b & needs[0]) == needs[0]) { ready = depth; break; }
        for (Board b : front)
            if (b & 1) {
                if (reach < 0) reach = depth;
                if (reach_with[popcount(b)] < 0) reach_with[popcount(b)] = depth;
            }
        if (member(front, 1)) { clean = depth; break; }
        next.clear();
        for (Board b : front) {
            bool full = popcount(b) >= S;
            for (int n = 0; n < NODES; ++n) {
                if ((b & needs[n]) != needs[n] || (full && !(b & bit(n)))) continue;
                Board c = canonical(H, b ^ bit(n));
                if (!member(front, c) && !member(prev, c)) next.push_back(c);
            }
        }
        std::sort(next.begin(), next.end());
        next.erase(std::unique(next.begin(), next.end()), next.end());
        prev.swap(front);
        front.swap(next);
    }
    if (!want.empty()) {
        long goal = want == "clean" ? clean : reach;
        if (goal < 0) { std::cerr << "unreachable\n"; return 3; }
        // Walk back through the kept layers along canonical boards ...
        std::vector<Board> path(goal + 1);
        for (Board b : layers[goal]) if (want == "clean" ? b == 1 : (b & 1)) { path[goal] = b; break; }
        for (long d = goal; d > 0; --d) {
            Board b = path[d];
            bool found = false;
            for (int n = 0; n < NODES && !found; ++n) {
                Board c = canonical(H, b ^ bit(n));
                if (member(layers[d - 1], c)) {
                    Board e = c;
                    bool full = popcount(e) >= S;
                    for (int m = 0; m < NODES; ++m)
                        if ((e & needs[m]) == needs[m] && !(full && !(e & bit(m))) &&
                            canonical(H, e ^ bit(m)) == b) { path[d - 1] = e; found = true; break; }
                }
            }
            if (!found) { std::cerr << "walk back failed\n"; return 4; }
        }
        // ... then replay it forward on actual boards.
        Board a = 0;
        for (long d = 0; d < goal; ++d) {
            bool full = popcount(a) >= S;
            int pick = -1;
            for (int n = 0; n < NODES; ++n)
                if ((a & needs[n]) == needs[n] && !(full && !(a & bit(n))) &&
                    canonical(H, a ^ bit(n)) == path[d + 1]) { pick = n; break; }
            if (pick < 0) { std::cerr << "replay failed\n"; return 5; }
            a ^= bit(pick);
            std::cout << d + 1 << " " << ((a & bit(pick)) ? "+" : "-") << label(H, 0, pick)
                      << " " << popcount(a) << "\n";
        }
    }
    std::cout << "height " << H << " slots " << S << " reach " << reach
              << " clean " << clean << " boards " << total << " widest " << widest;
    std::cout << " ready " << ready << " reach_at_most";
    long best = -1;
    for (int c = 1; c <= S; ++c) {
        if (reach_with[c] >= 0 && (best < 0 || reach_with[c] < best)) best = reach_with[c];
        std::cout << " " << best;
    }
    std::cout << std::endl;
    return 0;
}
