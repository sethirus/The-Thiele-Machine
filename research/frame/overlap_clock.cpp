// Exact zero-erasure distance on the clean 16-link benchmark.
// Store each sorted board as five bytes. Code zero is the blank.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <vector>

using Board = std::uint64_t;
using Word = unsigned;
std::array<Word, 65536> code{};
std::array<Word, 137> bits{};

struct Search {
    std::unordered_set<Board> seen;
    std::vector<Board> layer;
    explicit Search(Board start) : seen{start}, layer{start} {}
    bool grow(const Search &other, int pairs) {
        std::vector<Board> next;
        for (Board b : layer) {
            std::array<Word, 5> rows;
            int used = 0;
            for (Word &x : rows) {
                x = b & 255;
                used += __builtin_popcount(bits.at(x)) == 2;
                b >>= 8;
            }
            for (int i = 0; i < 5; ++i) {
                if (i && rows[i] == rows[i-1]) continue;
                Word keys = 1;
                for (int j = 0; j < 5; ++j) {
                    Word w = bits[rows[j]];
                    if (j != i && __builtin_popcount(w) == 1) keys |= (w << 1) & 65535;
                }
                Word old = bits[rows[i]];
                for (; keys; keys &= keys-1) {
                    Word w = old ^ (keys & -keys);
                    int size = __builtin_popcount(w);
                    if (size > 2 || (size == 2 && used == pairs)) continue;
                    auto target = rows;
                    target[i] = code[w];
                    std::sort(target.begin(), target.end());
                    Board a = 0;
                    for (auto r : target) a = (a << 8) | r;
                    if (seen.insert(a).second) {
                        if (other.seen.count(a)) return true;
                        next.push_back(a);
                    }
                }
            }
        }
        layer.swap(next);
        return false;
    }
};

int main() {
    unsigned n = 0;
    for (Word w=0; w<65536; ++w) {
        if (__builtin_popcount(w) <= 2) {
            bits.at(n) = w;
            code[w] = n++;
        }
    }
    if (n != bits.size()) return 1;
    for (int pairs : {0, 1, 5}) {
        Search start(0), end(code[32768]);
        for (int tick=1; ; ++tick) {
            Search &side = tick%2 ? start : end;
            if (side.grow(tick%2 ? end : start, pairs)) {
                std::cout << pairs << " distance " << tick << std::endl;
                break;
            }
            if (side.layer.empty()) return 1;
            std::cout << pairs << " through " << tick << " " << start.seen.size()
                      << " " << end.seen.size() << std::endl;
        }
    }
}
