// Recompute the two threshold columns using the suffix reports in Hills.v.
// This checks the arithmetic of the proposed place-once recursion.
// It does not prove that the recursion includes every relevant tree play.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <string>
#include <utility>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
constexpr int cap = 53;
constexpr int heights = 9;

struct Profile {
    // At handoff the root stays permanently, or it awaits a later lift.
    // In the first case end == kept. In the second, at least the root is due.
    std::size_t left = 0, right = 0;
    int end = 0;
    int kept = 0;
    std::array<int, cap + 1> high{};
    bool permanent() const { return end == kept; }

    bool dominates(const Profile& other) const {
        if (permanent() != other.permanent()) return false;
        if (end > other.end || kept > other.kept) return false;
        for (int i = 0; i <= end; ++i)
            if (high[i] > other.high[i]) return false;
        return true;
    }

    // A repeated high at a larger floor already implies the earlier one.
    std::vector<int> corners() const {
        std::vector<int> out;
        for (int i = 0; i < end; ++i)
            if (high[i] > high[i + 1]) out.push_back(i);
        out.push_back(end);
        return out;
    }
};

void retain(std::vector<Profile>& frontier, const Profile& p) {
    for (const auto& a : frontier)
        if (a.dominates(p)) return;
    frontier.erase(std::remove_if(frontier.begin(), frontier.end(),
        [&](const Profile& a) { return p.dominates(a); }), frontier.end());
    frontier.push_back(p);
}

Profile combine(const Profile& a, const Profile& b,
                const std::vector<int>& left, const std::vector<int>& right) {
    Profile p;
    p.end = a.end + b.end;
    p.kept = a.kept + b.kept;
    for (int i : left) p.high[i] = a.high[i];
    for (int j : right) p.high[j] = std::max(p.high[j], b.high[j]);
    for (int i : left)
        for (int j : right) {
            int forced = std::min(a.high[i] + j, b.high[j] + i);
            p.high[i + j] = std::max(p.high[i + j], forced);
        }
    for (int i = p.end; i > 0; --i)
        p.high[i - 1] = std::max(p.high[i - 1], p.high[i]);
    return p;
}
// Reconstruct a candidate history from the child indices. Signed moves
// put a positive heap label down or lift the corresponding negative one.
// The certificate consumer only gets the absolute, zero-based addresses.
using Moves = std::vector<int>;
struct History { Moves moves, pending; };
std::array<std::vector<Profile>, heights> layers;

struct Block { int drop; std::size_t stop; };

Block next(const Moves& moves, std::size_t pos) {
    Block answer{-1, pos};
    int high = 0, load = 0;
    for (; pos < moves.size(); ++pos) {
        load += moves[pos] > 0 ? 1 : -1;
        if (load >= high) {
            high = load;
            answer = {0, pos+1};
        } else if (high-load >= answer.drop) {
            answer = {high-load, pos+1};
        }
    }
    return answer;
}

History merge(History a, History b) {
    History result;
    std::size_t i = 0, j = 0;
    while (i < a.moves.size() || j < b.moves.size()) {
        const auto left = next(a.moves, i), right = next(b.moves, j);
        if (left.drop >= right.drop) {
            while (i < left.stop) result.moves.push_back(a.moves[i++]);
        } else {
            while (j < right.stop) result.moves.push_back(b.moves[j++]);
        }
    }
    result.pending = std::move(a.pending);
    result.pending.insert(result.pending.end(), b.pending.begin(), b.pending.end());
    return result;
}

History build(int h, int root, std::size_t index) {
    const auto& p = layers.at(h).at(index);
    History result;
    if (h > 0)
        result = merge(build(h-1, 2*root, p.left), build(h-1, 2*root+1, p.right));
    result.moves.push_back(root);
    if (p.permanent()) {
        result.moves.insert(result.moves.end(), result.pending.begin(), result.pending.end());
        result.pending.clear();
    } else {
        result.pending.insert(result.pending.begin(), -root);
    }
    return result;
}

void output(int h, int room, std::size_t i, std::size_t j) {
    auto before = merge(build(h-1, 2, i), build(h-1, 3, j));
    if (!before.pending.empty()) throw std::logic_error("unfinished child");
    int fill = room - 1 - layers[h-1][i].end - layers[h-1][j].end;
    Moves prefix;
    for (auto it = before.moves.rbegin(); it != before.moves.rend(); ++it) {
        if (*it < 0 && fill > 0) --fill;
        else prefix.push_back(std::abs(*it)-1);
    }
    if (fill != 0) throw std::logic_error("missing lifts");
    std::cout << h << ' ' << room;
    for (auto it = prefix.rbegin(); it != prefix.rend(); ++it) std::cout << ' ' << *it;
    std::cout << '\n';
}
} // namespace

int main(int argc, char** argv) {
    const bool plays = argc == 2 && std::string(argv[1]) == "--plays";
    if (argc != 1 && !plays) return 2;
    Profile leaf;
    leaf.end = 1;
    leaf.high[0] = leaf.high[1] = 1;
    std::vector<Profile> children{leaf};
    leaf.kept = 1;
    children.push_back(leaf);
    for (int h = 1; h <= heights; ++h) {
        std::vector<std::vector<int>> corners;
        for (const auto& p : children) corners.push_back(p.corners());
        std::size_t ri = 0, rj = 0, ci = 0, cj = 0;
        int reach = cap + 1, clean = cap + 1;
        std::vector<Profile> next;
        for (std::size_t i = 0; i < children.size(); ++i) {
            for (std::size_t j = 0; j <= i; ++j) {
                const auto& a = children[i];
                const auto& b = children[j];
                int top = a.end + b.end + 1;
                if (top > cap) continue;
                Profile p = combine(a, b, corners[i], corners[j]);
                if (p.high[0] > cap) continue;
                if (a.permanent() && b.permanent()) {
                    if (std::max(p.high[0], top) < reach) { ri = i; rj = j; }
                    if (std::max(p.high[0] + 1, top) < clean) { ci = i; cj = j; }
                    reach = std::min(reach, std::max(p.high[0], top));
                    clean = std::min(clean, std::max(p.high[0] + 1, top));
                }
                if (h == heights) continue;
                // Placing the root raises all surviving highs to at least top.
                // Later lifts can only lower the last surviving floor.
                for (int k = 0; k <= top; ++k)
                    p.high[k] = std::max(p.high[k], top);
                p.left = i;
                p.right = j;
                p.end = top;
                retain(next, p);  // root awaits a lift
                ++p.kept;
                p.end = p.kept;
                retain(next, p);  // root stays, lift all pending descendants
            }
        }
        if (reach > cap || clean > cap) throw std::logic_error("cap too small");
        if (plays) {
            layers[h-1] = std::move(children);
            output(h, reach, ri, rj);
            output(h, clean, ci, cj);
        } else std::cout << h << ' ' << reach << ' ' << clean << '\n';
        children.swap(next);
    }
}
