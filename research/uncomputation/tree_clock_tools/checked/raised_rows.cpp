// Extract the sparse part of the branch proof for the saved price table.
// The file records proposed corrections and local card distances. Coq
// enumerates incoming ticks again from the full binary trees.
#include <fstream>
#define main visit_main
#include "../visit_search.cpp"
#undef main

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    ios::sync_with_stdio(false);
    stock = stoi(argv[1]);
    if (stock != 11 && stock != 12) return 2;
    read_cards();
    check_grids();
    ifstream table(argv[2]);
    string kind;
    int price;
    Word key;
    while (table >> kind >> dec >> price >> hex >> key) {
        if (kind != "price") continue;
        Reverse r(key);
        int n = length(key);
        int best = inf;
        for (size_t i = 1; i < cards.size(); ++i)
            if (cards[i].load == n && cards[i].root)
                best = min(best, r.distance.back()[i]);
        if (price <= best) continue;
        r.certify(n, price);
        // Prices from the graph only, before taking the maximum with a
        // board correction. Include every allowed flip, even symmetric ones.
        auto report = [&](int a, Word w) {
            r.reset_board(w);
            int id = r.label[0];
            cout << "base " << hex << key << dec << ' ' << r.caps.size()-1-a
                 << ' ' << hex << w << dec << ' ' << id << ' '
                 << r.distance.at(a).at(id) << '\n';
        };
        for (int a = 0; a < int(r.caps.size()); ++a) {
            vector<pair<Word, int>> rows(r.visited[a].begin(), r.visited[a].end());
            sort(rows.begin(), rows.end());
            for (auto [shape, budget] : rows) {
                cout << "lift " << hex << key << dec << ' ' << r.caps.size()-1-a << ' '
                     << hex << expand(shape) << dec << ' ' << budget+1 << '\n';
                Word w = expand(shape);
                if (a && __builtin_popcountll(w) <= r.level[a]) report(a-1, w);
                for (int x = 0; x < places; ++x) {
                    if (x < 31 && ((w >> (2*x+1)) & 3) != 3) continue;
                    Word v = w ^ (Word(1) << x);
                    if (__builtin_popcountll(v) <= r.caps[a]) report(a, v);
                }
            }
        }
    }
    cerr << proofs << " tables, " << raised << " rows, " << predecessors << " incoming moves\n";
    if (!table.eof() || !proofs) return 3;
}
