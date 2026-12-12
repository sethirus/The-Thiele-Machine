// Shortest zero-mark clean penny play up to swapping children of a complete tree.
// Preorder numbering keeps every subtree in a contiguous block of bits.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Board = std::uint64_t;
using Parents = std::unordered_map<Board, Board>;

class Tree {
    int height, slots, nodes;
    std::vector<Board> needs;
    std::vector<std::vector<Board>> tables;

    Board combine(int h, Board board) const {
        int width = (1 << h) - 1;
        Board mask = (Board(1) << width) - 1;
        Board left = canonical(h - 1, (board >> 1) & mask);
        Board right = canonical(h - 1, board >> (width + 1));
        if (left > right) std::swap(left, right);
        return (board & 1) | (left << 1) | (right << (width + 1));
    }
    Board canonical(int h, Board board) const {
        if (!board || !h) return board;
        if (h < int(tables.size())) return tables[h][board];
        return combine(h, board);
    }
    void branches(int h, int root) {
        if (!h) return;
        int left = root + 1, right = root + (1 << h);
        needs[root] = (Board(1) << left) | (Board(1) << right);
        branches(h - 1, left);
        branches(h - 1, right);
    }
    template<class F> void neighbors(Board board, F visit) const {
        bool full = __builtin_popcountll(board) == slots;
        for (int n = 0; n < nodes; ++n) {
            Board bit = Board(1) << n;
            if ((board & needs[n]) == needs[n] && (!full || (board & bit)))
                if (visit(n, board ^ bit)) return;
        }
    }
public:
    Tree(int h, int s): height(h), slots(s), nodes((1 << (h + 1)) - 1), needs(nodes) {
        branches(h, 0);
        tables.push_back({0, 1});
        for (int d = 1; d <= std::min(3, h); ++d) {
            std::vector<Board> table(Board(1) << ((1 << (d + 1)) - 1));
            for (Board b = 0; b < table.size(); ++b) table[b] = combine(d, b);
            tables.push_back(std::move(table));
        }
    }
    std::vector<int> clean(bool merge_mirrors = true, std::size_t *records = nullptr) const {
        auto key = [&](Board board) { return merge_mirrors ? canonical(height, board) : board; };
        Parents prev[2] = {{{0, 0}}, {{1, 1}}};
        std::vector<Board> front[2] = {{0}, {1}};
        Board meet = 0;
        bool found = false;
        while (!found) {
            int i = front[1].size() < front[0].size();
            if (front[i].empty()) throw std::runtime_error("unreachable");
            std::vector<Board> next;
            for (Board b : front[i]) {
                neighbors(b, [&](int, Board candidate) {
                    Board c = key(candidate);
                    if (prev[i].emplace(c, b).second) {
                        next.push_back(c);
                        if (prev[1-i].count(c)) { meet = c; found = true; }
                    }
                    return found;
                });
                if (found) break;
            }
            front[i] = std::move(next);
        }
        std::vector<Board> path;
        for (Board b = meet; b; b = prev[0].at(b)) path.push_back(b);
        std::reverse(path.begin(), path.end());
        for (Board b = meet; b != 1;) { b = prev[1].at(b); path.push_back(b); }
        Board actual = 0;
        std::vector<int> moves;
        for (Board dest : path) {
            bool matched = false;
            neighbors(actual, [&](int n, Board after) {
                if (key(after) != dest) return false;
                actual = after; moves.push_back(n); matched = true; return true;
            });
            if (!matched) throw std::logic_error("orbit path failed to lift");
        }
        if (records) *records = prev[0].size() + prev[1].size();
        return moves;
    }
};
int main(int argc, char **argv) {
    const bool compare = argc == 4 && std::string(argv[3]) == "--compare";
    if (argc != 3 && !compare) return 1;
    int h = std::stoi(argv[1]), s = std::stoi(argv[2]);
    if (h < 1 || h > 5 || s < 1) return 2;
    Tree tree(h, s);
    if (compare) {
        for (bool merge : {false, true}) {
            std::size_t records;
            auto path = tree.clean(merge, &records);
            std::cout << (merge ? "mirror classes" : "numbered boards")
                      << ": moves=" << path.size() << " search records=" << records << '\n';
        }
        return 0;
    }
    for (int node : tree.clean()) std::cout << node << ' ';
    std::cout << '\n';
}
