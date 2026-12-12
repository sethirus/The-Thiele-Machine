// Generate the five-register shortest-time certificate after the two-bit
// reduction. Usage: generate_ch22_five_layers OUTPUT [WITNESS_DIRECTORY]
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Key = std::uint64_t;
constexpr unsigned registers = 5, last_answer = 31, horizon = 105;
constexpr unsigned codes = 1 + last_answer * (last_answer + 1) / 2;
constexpr Key empty_slot = std::numeric_limits<Key>::max();
using Board = std::array<unsigned, registers>;

class Distances {
    std::vector<Key> keys = std::vector<Key>(1024, empty_slot);
    std::vector<unsigned char> labels = std::vector<unsigned char>(1024);
    std::size_t used = 0;

    std::size_t slot(Key key) const {
        Key hash = key ^ (key >> 23);
        hash *= 0x2127599bf4325c37ULL;
        std::size_t pos = (hash ^ (hash >> 47)) & (keys.size() - 1);
        while (keys[pos] != empty_slot && keys[pos] != key)
            pos = (pos + 1) & (keys.size() - 1);
        return pos;
    }

    void grow() {
        auto old_keys = std::move(keys);
        auto old_labels = std::move(labels);
        keys.assign(2 * old_keys.size(), empty_slot);
        labels.resize(keys.size());
        for (std::size_t i = 0; i < old_keys.size(); ++i) {
            if (old_keys[i] == empty_slot)
                continue;
            auto pos = slot(old_keys[i]);
            keys[pos] = old_keys[i];
            labels[pos] = old_labels[i];
        }
    }

public:
    bool insert(Key key, unsigned tick) {
        if (4 * used >= 3 * keys.size())
            grow();
        auto pos = slot(key);
        if (keys[pos] == key)
            return false;
        keys[pos] = key;
        labels[pos] = tick;
        ++used;
        return true;
    }

    unsigned get(Key key) const {
        auto pos = slot(key);
        return keys[pos] == key ? labels[pos] : 255;
    }

    void write(const std::filesystem::path& path) const {
        std::vector<Key> sorted;
        sorted.reserve(used);
        for (auto key : keys)
            if (key != empty_slot)
                sorted.push_back(key);
        std::sort(sorted.begin(), sorted.end());
        std::ofstream out(path, std::ios::binary);
        out.exceptions(std::ios::failbit | std::ios::badbit);
        auto write_uint = [&](Key value) {
            while (value >= 128) {
                out.put(static_cast<char>((value & 127) | 128));
                value >>= 7;
            }
            out.put(static_cast<char>(value));
        };
        write_uint(sorted.size());
        Key previous = 0;
        for (auto key : sorted) {
            write_uint(key - previous);
            out.put(static_cast<char>(get(key)));
            previous = key;
        }
        out.close();
        std::cout << used << " rows through tick 104\n";
    }
};

struct Game {
    std::array<unsigned, codes> values{}, whole{};
    std::array<std::array<int, 32>, codes> toggles{};

    Game() {
        unsigned id = 1;
        for (unsigned high = 1; high <= last_answer; ++high)
            for (unsigned low = 0; low < high; ++low, ++id) {
                values[id] = (1u << (high - 1)) | (low ? (1u << (low - 1)) : 0);
                whole[id] = low ? 0 : high;
            }
        for (unsigned i = 0; i < codes; ++i)
            for (unsigned bit = 1; bit <= last_answer; ++bit) {
                auto next = values[i] ^ (1u << (bit - 1));
                auto found = std::lower_bound(values.begin(), values.end(), next);
                toggles[i][bit] = found != values.end() && *found == next ? found - values.begin() : -1;
            }
    }

    Board unpack(Key key) const {
        Board board{};
        for (auto it = board.rbegin(); it != board.rend(); ++it) {
            *it = key & 511;
            key >>= 9;
        }
        return board;
    }

    template<class Visit>
    void successors(Key key, Visit visit) const {
        auto board = unpack(key);
        std::uint64_t enabled = 1;
        for (auto id : board)
            enabled |= std::uint64_t{1} << whole[id];
        for (unsigned i = 0; i < registers; ++i) {
            auto old = board[i];
            if (i && old == board[i - 1])
                continue;
            auto choices = enabled;
            if (whole[old] && (i + 1 == registers || old != board[i + 1]))
                choices &= ~(std::uint64_t{1} << whole[old]);
            for (; choices; choices &= choices - 1) {
                unsigned bit = std::countr_zero(choices) + 1;
                if (bit > last_answer || toggles[old][bit] < 0)
                    continue;
                auto next = board;
                next[i] = toggles[old][bit];
                auto reached = whole[next[i]];
                std::sort(next.begin(), next.end());
                Key packed = 0;
                for (auto id : next)
                    packed = (packed << 9) | id;
                visit(packed, reached);
            }
        }
    }

    void witness(Key goal, unsigned tick, const Distances& distances,
                 const std::filesystem::path& path) const {
        std::vector<Key> boards{goal};
        while (tick) {
            Key predecessor = empty_slot;
            successors(boards.back(), [&](Key candidate, unsigned) {
                if (predecessor == empty_slot && distances.get(candidate) == tick - 1)
                    predecessor = candidate;
            });
            if (predecessor == empty_slot)
                throw std::runtime_error("missing predecessor");
            boards.push_back(predecessor);
            --tick;
        }
        std::ofstream out(path);
        out.exceptions(std::ios::failbit | std::ios::badbit);
        for (auto it = boards.rbegin(); it != boards.rend(); ++it) {
            for (auto id : unpack(*it))
                out << values[id] << ' ';
            out << '\n';
        }
    }
};

int main(int argc, char** argv) {
    if (argc < 2 || argc > 3) {
        std::cerr << "usage: generate_ch22_five_layers OUTPUT [WITNESS_DIRECTORY]\n";
        return 1;
    }
    Game game;
    Distances dist;
    dist.insert(0, 0);
    unsigned furthest = 0;
    std::vector<Key> layer{0};
    for (unsigned tick = 1; tick <= horizon; ++tick) {
        std::vector<Key> next;
        for (auto board : layer)
            game.successors(board, [&](Key new_board, unsigned answer) {
                if (answer > furthest) {
                    furthest = answer;
                    std::cout << "answer " << answer << " at tick " << tick << std::endl;
                    if (argc == 3)
                        game.witness(new_board, tick, dist, std::filesystem::path(argv[2]) /
                                     ("answer-" + std::to_string(answer) + ".txt"));
                }
                if (tick < horizon && dist.insert(new_board, tick))
                    next.push_back(new_board);
            });
        layer.swap(next);
    }
    dist.write(argv[1]);
}
