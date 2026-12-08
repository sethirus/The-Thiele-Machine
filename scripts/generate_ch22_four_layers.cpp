// Generate the distance certificate for the plain four-register clock.
// A row is four sorted 15-bit registers. Bit zero denotes answer one.
// The verifier translates these to the book's Coq numbering.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using Registers = std::array<unsigned, 4>;
using Key = std::uint64_t;
constexpr unsigned width = 15;
constexpr unsigned deadline = 38;

Key pack(const Registers& registers) {
    Key key = 0;
    for (auto value : registers)
        key = (key << width) | value;
    return key;
}

Registers unpack(Key key) {
    Registers registers{};
    for (auto it = registers.rbegin(); it != registers.rend(); ++it) {
        *it = key & ((1u << width) - 1);
        key >>= width;
    }
    return registers;
}

void write_delta(std::ostream& output, Key n) {
    while (n >= 128) {
        output.put(static_cast<char>((n & 127) | 128));
        n >>= 7;
    }
    output.put(static_cast<char>(n));
}

int main(int argc, char** argv) {
    if (argc != 2) {
        std::cerr << "usage: generate_ch22_four_layers OUTPUT\n";
        return 1;
    }
    std::unordered_map<Key, unsigned char> distance{{0, 0}};
    std::vector<Key> layer{0};
    for (unsigned tick = 1; tick < deadline; ++tick) {
        std::vector<Key> next;
        for (Key key : layer) {
            auto registers = unpack(key);
            for (unsigned i = 0; i < registers.size(); ++i) {
                if (i && registers[i] == registers[i-1])
                    continue;
                unsigned enabled = 1;
                for (unsigned j = 0; j < registers.size(); ++j)
                    if (j != i && std::has_single_bit(registers[j]))
                        enabled |= registers[j] << 1;
                if (enabled >= 1u << width)
                    throw std::runtime_error("a move goes beyond the certificate's key width");
                while (enabled) {
                    unsigned bit = enabled & -enabled;
                    enabled ^= bit;
                    auto updated = registers;
                    updated[i] ^= bit;
                    std::sort(updated.begin(), updated.end());
                    Key successor = pack(updated);
                    if (distance.emplace(successor, tick).second)
                        next.push_back(successor);
                }
            }
        }
        layer.swap(next);
    }
    std::vector<Key> keys;
    keys.reserve(distance.size());
    for (const auto& [key, ticks] : distance)
        keys.push_back(key);
    std::sort(keys.begin(), keys.end());
    std::ofstream output(argv[1], std::ios::binary);
    output.exceptions(std::ios::badbit | std::ios::failbit);
    write_delta(output, keys.size());
    Key previous = 0;
    for (Key key : keys) {
        write_delta(output, key - previous);
        output.put(static_cast<char>(distance.at(key)));
        previous = key;
    }
    output.close();
    std::cout << keys.size() << " rows through tick 37\n";
}
