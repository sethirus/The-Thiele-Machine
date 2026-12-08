// Generate the height-five distance rows. Child subtrees of equal shape
// are interchangeable. The independent Coq checker uses the numbered tree.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using Code = std::uint64_t;
using Labels = std::array<unsigned char, 13>;
constexpr unsigned height = 5;

constexpr std::array<Code, height> bases{2, 6, 72, 10368, 214990848};

Code encode(unsigned level, bool held, Code left, Code right) {
    if (left > right)
        std::swap(left, right);
    Code pair = level == 1 ? left + right : left + bases[level - 1] * right;
    return 2 * pair + held;
}

std::pair<Code, Code> children(unsigned level, Code board) {
    Code pair = board >> 1;
    if (level == 1)
        return {pair == 2, pair >= 1};
    return {pair % bases[level - 1], pair / bases[level - 1]};
}

struct Move {
    Code board;
    unsigned mark;
    bool placement;
};

class Tree {
    using Moves = std::vector<Move>;
    std::array<std::unordered_map<Code, Moves>, height> move_cache;
    std::array<std::unordered_map<Code, unsigned>, height> sizes;

    const Moves& child_moves(unsigned level, Code board) {
        auto it = move_cache[level].find(board);
        if (it != move_cache[level].end())
            return it->second;
        return move_cache[level].emplace(board, moves(level, board, true)).first->second;
    }

public:
    unsigned population(unsigned level, Code board) {
        if (!level || !board)
            return board != 0;
        if (level < height) {
            auto it = sizes[level].find(board);
            if (it != sizes[level].end())
                return it->second;
        }
        auto [left, right] = children(level, board);
        unsigned count = (board & 1) + population(level - 1, left) + population(level - 1, right);
        if (level < height)
            sizes[level].emplace(board, count);
        return count;
    }

    Moves moves(unsigned level, Code board, bool allow_placement) {
        Moves result;
        auto [left, right] = level ? children(level, board) : std::pair<Code, Code>{0, 0};
        bool held = board & 1;
        bool ready = !level || ((left & 1) && (right & 1));
        if (held || (ready && allow_placement))
            result.push_back({board ^ 1, unsigned(!ready), !held});
        if (level) {
            auto change_child = [&](Code child, Code other) {
                for (auto step : child_moves(level - 1, child))
                    if (allow_placement || !step.placement)
                        result.push_back({encode(level, held, other, step.board), step.mark, step.placement});
            };
            change_child(left, right);
            if (left != right)
                change_child(right, left);
        }
        return result;
    }
};

void write_uint(std::ostream& out, Code value) {
    while (value >= 128) {
        out.put(static_cast<char>((value & 127) | 128));
        value >>= 7;
    }
    out.put(static_cast<char>(value));
}

void generate(unsigned tree_height, unsigned room, unsigned max_marks, unsigned horizon, const char* path) {
    Tree tree;
    Labels unseen;
    unseen.fill(255);
    std::unordered_map<Code, Labels> distances{{0, unseen}};
    distances.at(0)[0] = 0;
    std::vector<std::pair<Code, unsigned>> layer{{0, 0}};
    for (unsigned tick = 1; tick < horizon; ++tick) {
        std::vector<std::pair<Code, unsigned>> next;
        for (auto [board, spent] : layer) {
            for (auto step : tree.moves(tree_height, board, tree.population(tree_height, board) < room)) {
                unsigned marks = spent + step.mark;
                if (marks > max_marks)
                    continue;
                auto& labels = distances.try_emplace(step.board, unseen).first->second;
                if (labels[marks] == 255) {
                    labels[marks] = tick;
                    next.emplace_back(step.board, marks);
                }
            }
        }
        layer.swap(next);
    }
    std::vector<Code> keys;
    keys.reserve(distances.size());
    for (const auto& entry : distances)
        keys.push_back(entry.first);
    std::sort(keys.begin(), keys.end());
    std::ofstream out(path, std::ios::binary);
    out.exceptions(std::ios::failbit | std::ios::badbit);
    write_uint(out, keys.size());
    Code previous = 0;
    for (Code board : keys) {
        write_uint(out, board - previous);
        previous = board;
        unsigned best = horizon;
        for (unsigned b = 0; b <= max_marks; ++b) {
            best = std::min(best, unsigned(distances.at(board)[b]));
            out.put(static_cast<char>(best));
        }
    }
    out.close();
    std::cout << keys.size() << " rows for " << room << " pennies\n";
}

int main(int argc, char** argv) {
    if (argc == 3 && std::string(argv[1]) == "pace4") {
        generate(4, 6, 4, 57, argv[2]);
        return 0;
    }
    if (argc == 3 && std::string(argv[1]) == "pace5") {
        generate(5, 7, 12, 120, argv[2]);
        return 0;
    }
    if (argc != 3 || std::string(argv[1]).size() != 1 || argv[1][0] < '7' || argv[1][0] > '9') {
        std::cerr << "usage: generate_ch22_tree_layers {7|8|9|pace4|pace5} OUTPUT\n";
        return 1;
    }
    unsigned room = argv[1][0] - '0';
    constexpr std::array<unsigned, 3> horizons{241, 190, 161};
    generate(5, room, 3, horizons[room - 7], argv[2]);
}
