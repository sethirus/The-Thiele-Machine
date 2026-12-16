// Exact independent BFS. No cap from the conjectured wall is used to reject a move.
// The bit address is the combinatorial rank, with disjoint blocks for size and marks.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <vector>

using Word = std::uint64_t;
static Word choose[129][8];

static void run(int slots, int limit, int length) {
    Word first[8] = {}, stride = 0;
    for (int n = 0; n <= slots; ++n) {
        first[n] = stride;
        stride += choose[length][n];
    }
    std::unique_ptr<Word, decltype(&std::free)> seen(
        static_cast<Word*>(std::calloc((stride*(limit+1)+63)/64, sizeof(Word))), &std::free);
    if (!seen) throw std::bad_alloc();
    seen.get()[0] = 1;
    std::vector<Word> layer{0}, next;
    std::vector<std::vector<int>> times(limit+1, std::vector<int>(length+1, -1));
    Word count = 0;
    for (int tick = 0; !layer.empty(); ++tick) {
        count += layer.size();
        for (Word state : layer) {
            const int m = int(state >> 56);
            const Word board = state & ((Word(1)<<56)-1);
            int x[9] = {}, n = 0;
            for (Word a = board; a; a >>= 8) x[++n] = a & 255;
            x[n+1] = length+2;
            Word rank = first[n], removed[8] = {}, inserted[8] = {};
            for (int i = n; i > 0; --i) {
                const int a = x[i]-1;
                rank += choose[a][i];
                removed[i-1] = removed[i] + choose[a][i-1] - choose[a][i];
                if (n < slots) inserted[i-1] = inserted[i] + choose[a][i+1] - choose[a][i];
            }
            auto add = [&](Word key, Word addr) {
                auto &cell = seen.get()[addr/64];
                Word flag = Word(1) << (addr%64);
                if (!(cell & flag)) {
                    cell |= flag;
                    next.push_back(key);
                }
            };
            for (int i = 0; i <= n; ++i) {
                Word low = (Word(1) << (8*i))-1;
                if (i) {
                    for (int b=m; b<=limit; ++b)
                        if (times[b][x[i]] < 0) times[b][x[i]] = tick;
                    const int cost = x[i] != x[i-1]+1;
                    if (m+cost <= limit) {
                        Word before = low >> 8;
                        Word sub = ((board >> 8) & ~before) | (board & before);
                        Word pos = rank - first[n] + first[n-1] - choose[x[i]-1][i] + removed[i];
                        add(sub | (Word(m+cost)<<56), pos + (m+cost)*stride);
                    }
                }
                if (n < slots && x[i]+1 < x[i+1]) {
                    if (x[i] >= length) throw std::logic_error("short strip");
                    Word ext = (board & low) | (Word(x[i]+1) << (8*i)) | ((board & ~low) << 8);
                    Word pos = rank - first[n] + first[n+1] + choose[x[i]][i+1] + inserted[i];
                    add(ext | (Word(m)<<56), pos + m*stride);
                }
            }
        }
        layer.swap(next);
        next.clear();
    }
    for (int m=0; m<=limit; ++m) {
        std::cout << slots << ' ' << m << ' ' << count;
        for (int i=1; i<=length; ++i) std::cout << ' ' << times[m][i];
        std::cout << std::endl;
    }
}

int main() {
    for (int i=0; i<=128; ++i) {
        choose[i][0] = 1;
        for (int j=1; j<=std::min(7,i); ++j)
            choose[i][j] = choose[i-1][j-1] + choose[i-1][j];
    }
    run(3,2,12);
    run(5,1,40);
    run(6,2,96);
    run(7,0,127);
}
