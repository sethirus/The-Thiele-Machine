// Unmarked visits and clean finishes on labelled triangles and square tables.
// Rebuild the whole component. Keep distance modulo three to recover witnesses.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Mask = std::uint64_t;
using namespace std;

struct Grid {
    vector<Mask> parents;
    unsigned side;
    bool triangle;
    Mask first_column = 0;

    Grid(unsigned s, bool tri) : side(s), triangle(tri) {
        unsigned previous = 0;
        for (unsigned r = 0; r < side; ++r) {
            unsigned start = parents.size();
            first_column |= Mask(1) << start;
            for (unsigned c = 0; c < (tri ? side - r : side); ++c) {
                Mask p = 0;
                if (r) {
                    p |= Mask(1) << (previous + c);
                    if (tri) p |= Mask(1) << (previous + c + 1);
                }
                if (!tri && c) p |= Mask(1) << (start + c - 1);
                parents.push_back(p);
            }
            previous = start;
        }
    }

    Mask enabled(Mask x) const {
        if (!triangle) {
            Mask above = (x << side) | ((Mask(1) << side) - 1);
            return above & ((x << 1) | first_column) & ((Mask(1) << parents.size()) - 1);
        }
        Mask bits = 0;
        for (unsigned i = 0; i < parents.size(); ++i)
            if ((x & parents[i]) == parents[i]) bits |= Mask(1) << i;
        return bits;
    }
};

// Within a given load, sort by largest differing occupied site.
// Each occupied site i with j-1 smaller sites skips choose(i,j) earlier boards.
struct Index {
    Mask choose[37][37]{}, start[38]{};
    Index(unsigned n, unsigned stock) {
        if (n > 36 || stock > n) throw logic_error("board size");
        for (unsigned i = 0; i <= n; ++i) {
            choose[i][0] = 1;
            for (unsigned j = 1; j <= i; ++j)
                choose[i][j] = choose[i-1][j] + choose[i-1][j-1];
        }
        for (unsigned j = 0; j <= stock; ++j)
            start[j+1] = start[j] + choose[n][j];
    }
    Mask operator()(Mask x) const {
        unsigned j = 0;
        Mask rank = 0;
        for (; x; x &= x-1) rank += choose[__builtin_ctzll(x)][++j];
        return start[j] + rank;
    }
};

void run(const Grid& grid, unsigned stock) {
    unsigned n = grid.parents.size();
    Index index(n, stock);
    vector<unsigned char> seen(index.start[stock+1], 0);
    vector<Mask> now{0}, next;
    seen[0] = 1;
    int visit = -1, clean = -1;
    Mask end = 0, top = Mask(1) << (n-1), count = 0;
    for (int t = 0; !now.empty(); ++t) {
        next.clear();
        count += now.size();
        for (auto x : now) {
            if ((x & top) && visit < 0) { visit = t; end = x; }
            if (x == top) clean = t;
            Mask bits = grid.enabled(x);
            if (unsigned(__builtin_popcountll(x)) == stock) bits &= x;
            for (; bits; bits &= bits-1) {
                Mask y = x ^ (bits & -bits);
                auto& color = seen.at(index(y));
                if (color == 0) {
                    color = 1 + (t+1)%3;
                    next.push_back(y);
                } else if (color != 1 + (t+1)%3 && color != 1 + (t+2)%3) {
                    throw logic_error("same layer on adjacent boards");
                }
            }
        }
        now.swap(next);
    }
    cout << n << ' ' << stock << ' ' << count << ' ' << visit << ' ' << clean;
    auto path = [&](Mask x, int t) {
        vector<unsigned> moves;
        while (t > 0) {
            bool found = false;
            for (unsigned i = 0; i < n; ++i) {
                if ((grid.parents[i] & x) != grid.parents[i]) continue;
                Mask y = x ^ (Mask(1) << i);
                if (unsigned(__builtin_popcountll(y)) <= stock && seen.at(index(y)) == 1 + (t-1)%3) {
                    x = y;
                    moves.push_back(i);
                    found = true;
                    break;
                }
            }
            if (!found) throw logic_error("missing predecessor");
            --t;
        }
        if (x) throw logic_error("wrong start");
        for (auto it = moves.rbegin(); it != moves.rend(); ++it) cout << ' ' << *it;
    };
    if (visit >= 0) path(end, visit);
    if (clean >= 0) path(top, clean);
    cout << endl;
}

int main(int argc, char** argv) {
    if (argc > 2 || (argc == 2 && string(argv[1]) != "--small")) return 2;
    for (unsigned side = 2; side <= (argc == 2 ? 4u : 7u); ++side)
        for (bool tri : {false, true}) if (tri || side <= 6) {
            Grid grid(side, tri);
            unsigned maximum = min<unsigned>(grid.parents.size(), side + (side == 6 && !tri ? 5 : 4));
            for (unsigned s = side; s <= maximum; ++s) run(grid, s);
        }
}
