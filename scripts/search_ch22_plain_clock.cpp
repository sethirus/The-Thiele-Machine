// Search the zero-erasure plain mixing game up to an inclusive tick limit.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

struct Board {
    std::array<std::uint32_t, 5> registers{};
    unsigned furthest_whole = 0;
    bool operator==(const Board&) const = default;
};

struct BoardHash {
    std::size_t operator()(const Board& board) const {
        std::uint64_t hash = board.furthest_whole;
        for (auto value : board.registers)
            hash = (hash ^ value) * 0x9e3779b185ebca87ULL;
        return hash ^ (hash >> 32);
    }
};

// Each of the d future whole answers must appear for the first time.
// Consecutive distinct unit vectors assigned to a register cost two flips.
// From its current value to its first assigned unit, an empty register can
// save one flip. A two-bit register can also save one if it already holds
// an unvisited bit. All other registers need at least two flips.
unsigned remaining_ticks(const Board& board, unsigned count, unsigned target) {
    unsigned credit = 0;
    for (unsigned i = 0; i < count; ++i) {
        auto value = board.registers[i];
        if (value == 0 || (std::popcount(value) == 2 && (value >> board.furthest_whole)))
            ++credit;
    }
    unsigned needed = target - board.furthest_whole;
    return needed + (needed > credit ? needed - credit : 0);
}

int search(unsigned count, unsigned target, unsigned limit, std::size_t cap) {
    const Board initial{};
    std::vector<Board> layer{initial};
    std::unordered_set<Board, BoardHash> visited{initial};
    for (unsigned depth = 0; depth < limit && !layer.empty(); ++depth) {
        std::vector<Board> next;
        for (const auto& board : layer) {
            unsigned enabled = 1;
            for (auto value : board.registers)
                if (std::has_single_bit(value))
                    enabled |= value << 1;

            for (unsigned i = 0; i < count; ++i) {
                auto old = board.registers[i];
                if (i > 0 && board.registers[i - 1] == old)
                    continue;
                auto choices = enabled;
                // The guard must be in another register. Sorted equal
                // registers use the first copy as the update target.
                if (std::has_single_bit(old) && (i + 1 == count || board.registers[i + 1] != old))
                    choices &= ~(old << 1);
                while (choices) {
                    auto bit = choices & -choices;
                    choices ^= bit;
                    Board candidate = board;
                    auto value = old ^ bit;
                    candidate.registers[i] = value;
                    if (std::has_single_bit(value))
                        candidate.furthest_whole = std::max<unsigned>(board.furthest_whole, std::bit_width(value));
                    if (candidate.furthest_whole == target) {
                        std::cout << "answer " << target << " reached at tick " << depth + 1 << '\n';
                        return 0;
                    }
                    if (remaining_ticks(candidate, count, target) > limit - depth - 1)
                        continue;
                    // Only the changed register can be out of order.
                    unsigned pos = i;
                    auto& ordered = candidate.registers;
                    while (pos > 0 && ordered[pos] < ordered[pos - 1]) {
                        std::swap(ordered[pos], ordered[pos - 1]);
                        --pos;
                    }
                    while (pos + 1 < count && ordered[pos] > ordered[pos + 1]) {
                        std::swap(ordered[pos], ordered[pos + 1]);
                        ++pos;
                    }
                    if (!visited.insert(candidate).second)
                        continue;
                    if (visited.size() >= cap) {
                        std::cout << "answer " << target << " unresolved at depth " << depth + 1
                                  << " after " << visited.size() << " states\n";
                        return 2;
                    }
                    next.push_back(candidate);
                }
            }
        }
        layer.swap(next);
    }
    std::cout << "answer " << target << " excluded through tick " << limit
              << " after " << visited.size() << " states\n";
    return 0;
}

int main(int argc, char** argv) {
    if (argc != 5) {
        std::cerr << "usage: search_ch22_plain_clock REGISTERS ANSWER TICK_LIMIT STATE_CAP\n";
        return 1;
    }
    try {
        auto number = [](const std::string& arg) {
            std::size_t end = 0;
            if (arg.empty() || arg.find_first_not_of("0123456789") != std::string::npos)
                throw std::invalid_argument("expected a nonnegative integer");
            auto value = std::stoull(arg, &end);
            if (end != arg.size())
                throw std::invalid_argument("invalid integer");
            return value;
        };
        auto count = number(argv[1]), target = number(argv[2]);
        auto limit = number(argv[3]), cap = number(argv[4]);
        if (count < 1 || count > 5 || target < 1 || target >= (1ULL << count) ||
            limit >= std::numeric_limits<unsigned>::max() || cap < 2 ||
            cap > std::numeric_limits<std::size_t>::max())
            throw std::invalid_argument("use 1 to 5 registers, a reachable answer and a state cap of at least 2");
        return search(count, target, limit, cap);
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
