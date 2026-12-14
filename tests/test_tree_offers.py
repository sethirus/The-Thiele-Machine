"""Check the visit search against full histories on the book's small boards."""
from pathlib import Path
import subprocess

TOOLS = Path(__file__).resolve().parents[1] / 'research/uncomputation/tree_clock_tools'


def highs(history):
    result = []
    for floor in range(1, history[-1] + 1):
        highest = 0
        for n in reversed(history):
            if n < floor:
                break
            highest = max(n, highest)
        result.append(highest)
    return tuple(result)


def test_stroll():
    # One leaf is held throughout both trips after the initial placement.
    histories = []
    for moves in ((3, 4, 5, 5, 4), (3, 4, 4)):
        held = set()
        loads = [0]
        for v in moves:
            held ^= {v}
            loads.append(len(held))
        assert held == {3}
        histories.append(loads)
    assert [highs(x) for x in histories] == [(3,), (2,)]
    assert [highs(x + [2]) for x in histories] == [(3, 2), (2, 2)]
    assert [highs(x + [0]) for x in histories] == [(), ()]


def test_drawer(tmp_path):
    # Use every bit board, without identifying even mirror images. Bits
    # zero and one are the leaves. Only their joint presence unlocks bit two.
    source = tmp_path / 'drawer.cpp'
    source.write_text(r"""
#define main visit_main
#include "visit_search.cpp"
#undef main

int main() {
    stock = 3;
    cards.resize(9);
    for (unsigned b = 0; b < 8; ++b) {
        Card &c = cards[b+1];
        c.load = __builtin_popcount(b);
        c.root = b >> 2;
        for (unsigned bit : {1, 2, 4})
            if (bit != 4 || (b & 3) == 3) c.edges.push_back((b ^ bit) + 1);
    }
    Drawer rows(9);
    auto quotes = frontier(5, [&](int c, int t, Word p) {
        rows.at(c).push_back(unpack(t,p));
    });
    verify_drawer(rows,quotes,5);
    if (quotes != vector<Offer>{{5,3}}) return 1;
    auto rejected = [](const Drawer &d, const vector<Offer> &q) {
        try { verify_drawer(d,q,5); }
        catch (const runtime_error &) { return true; }
        return false;
    };
    auto broken = rows;
    broken[7].clear(); // still a route via board 5, but missing board 6
    if (!rejected(broken,quotes)) return 2;
    broken = rows;
    broken[4].at(0).highs[1] = 0;
    if (!rejected(broken,quotes)) return 3;
    if (!rejected(rows,{{6,3}}) || !rejected(rows,{{5,4}})) return 4;
    verify_drawer(rows,{{0,0}},5); // a lower bound can be too generous
    rows[5].clear();
    verify_drawer(rows,{},4);
    if (!rejected(rows,quotes)) return 5;
    int n;
    while (cin >> n) {
        Word p = 0;
        for (int i = 0, a; i < n; ++i) {
            if (!(cin >> a)) return 6;
            p = step(p,a);
        }
        cout << p << '\n';
    }
}
""")
    exe = tmp_path / 'drawer'
    subprocess.run(['c++', '-std=c++17', '-Wall', '-Wextra', '-Werror',
                    '-I', str(TOOLS), str(source), '-o', str(exe)], check=True)
    # All short walks plus a trip through all twelve slots and back to zero.
    walks = [[0]]
    for _ in range(12):
        walks = [w + [k] for w in walks for k in (w[-1]-1, w[-1]+1) if k >= 0]
    walks += [list(range(13)) + list(range(11, k-1, -1)) for k in range(12)]
    data = ''.join(f"{len(w)} " + ' '.join(map(str, w)) + '\n' for w in walks)
    result = subprocess.run([str(exe)], input=data, text=True, stdout=subprocess.PIPE,
                            check=True).stdout.splitlines()
    # Eighteen directed moves. At five ticks board 4 has no obligation
    # to continue. At four ticks boards 5 and 6 stop too, right at the limit.
    assert [line.split(" finishes")[0] for line in result[:3]] == [
        '8 tickets, 16 arrows, 1',
        '8 tickets, 16 arrows, 1',
        '7 tickets, 12 arrows, 0',
    ]
    assert list(map(int, result[3:])) == [
        sum(h * 16**i for i, h in enumerate(highs(w))) for w in walks
    ]
