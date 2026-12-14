// Recompute the two threshold columns using the suffix reports in Hills.v.
// This checks the arithmetic of the proposed place-once recursion.
// It does not prove that the recursion includes every relevant tree play.
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
constexpr int cap = 53;
constexpr int heights = 9;

struct Profile {
    // At handoff the root stays permanently, or it awaits a later lift.
    // In the first case end == kept. In the second, at least the root is due.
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
} // namespace

int main() {
    Profile leaf;
    leaf.end = 1;
    leaf.high[0] = leaf.high[1] = 1;
    std::vector<Profile> children{leaf};
    leaf.kept = 1;
    children.push_back(leaf);
    for (int h = 1; h <= heights; ++h) {
        std::vector<std::vector<int>> corners;
        for (const auto& p : children) corners.push_back(p.corners());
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
                    reach = std::min(reach, std::max(p.high[0], top));
                    clean = std::min(clean, std::max(p.high[0] + 1, top));
                }
                if (h == heights) continue;
                // Placing the root raises all surviving highs to at least top.
                // Later lifts can only lower the last surviving floor.
                for (int k = 0; k <= top; ++k)
                    p.high[k] = std::max(p.high[k], top);
                p.end = top;
                retain(next, p);  // root awaits a lift
                ++p.kept;
                p.end = p.kept;
                retain(next, p);  // root stays, lift all pending descendants
            }
        }
        if (reach > cap || clean > cap) throw std::logic_error("cap too small");
        std::cout << h << ' ' << reach << ' ' << clean << '\n';
        children.swap(next);
    }
}
