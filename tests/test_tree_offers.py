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
    // Start with three slots. Change to two at load zero or one.
    // The root alone can be reached in five before the free change.
    Reverse costs(0x23);
    if (costs.distance[1][5]!=5 || costs.distance[1][8]!=inf) return 7;
    auto bad_price = [](const Reverse &r) {
        try { r.check_distances(); }
        catch (const runtime_error &) { return true; }
        return false;
    };
    auto faulty = costs;
    faulty.distance[0][2]=2;
    if (!bad_price(faulty)) return 8;
    faulty = costs;
    faulty.distance[1][1]=1;  // No ordinary move inequality sees this error.
    if (!bad_price(faulty)) return 9;
    faulty = costs;
    faulty.distance[0][1]=1;
    if (!bad_price(faulty)) return 10;
    for (auto &stage:costs.distance) fill(stage.begin(),stage.end(),0);
    costs.check_distances(); // A valid, uninformative floor.
    // At stock one only leaves can be placed. All single leaves have
    // the same card, whichever way the five pairs are turned.
    stock = 1;
    for (int h=1; h<=top; ++h) {
        auto &g=grid[h][0];
        g.rows.resize(3);
        g.rows[1]={{1,1},{2,2}};
        g.rows[2]={{1,2}};
    }
    cards={{},{0,0,{2}},{1,0,{1}}};
    check_grids();
    Reverse sparse(1);
    sparse.reset_board(Word(1)<<31);
    Word single=sparse.code[0];
    sparse.reset_board(Word(1)<<62);
    if (single!=sparse.code[0]) return 11;
    sparse.visited[0][single]=0;
    sparse.check_sparse();
    sparse.visited[0][single]=1; // The empty predecessor has price zero.
    try { sparse.check_sparse(); return 12; } catch (const runtime_error &) {}
    grid[3][0].rows[2].clear();
    try { check_grids(); return 13; } catch (const runtime_error &) {}
    stock=6;
    check_finishes();
    shapes.at({top,4}).pop_back();
    try { check_finishes(); return 14; } catch (const runtime_error &) {}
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


def test_comparison_replay():
    import pytest
    from research.uncomputation.tree_clock_tools.checked.visit_tables import check_output, source

    for stock, goal in [(11, 369), (12, 344)]:
        rows = (TOOLS / 'checked' / f'visit{stock}.txt').read_text()
        check_output(stock, 'graph checked\n' + rows)
        assert f'table {stock} prices {goal} offers=true' in source(stock)
        for kind in ['offer', 'price']:
            record = next(r for r in rows.splitlines() if r.startswith(kind + ' '))
            _, time, packed = record.split()
            for replacement in ['', f'{kind} {int(time)+1} {packed}', f'{kind} {time} {packed}1']:
                with pytest.raises(ValueError, match="visit search disagrees"):
                    check_output(stock, rows.replace(record, replacement, 1))


def test_same_count_different_board_prices():
    # Root 0, leaves 1 and 2. The count card alone has at most a one-step
    # bound on a singleton. All legal incoming moves must respect the raise.
    def price(x):
        return 6 - x.bit_count() if x & 1 else x.bit_count()

    distance = {0: 0}
    queue = [0]
    for x in queue:
        for bit in (1, 2, 4):
            if bit == 1 and x & 6 != 6:
                continue
            y = x ^ bit
            if y not in distance:
                distance[y] = distance[x] + 1
                queue.append(y)
            assert price(y) <= price(x) + 1
    assert len(distance) == 8
    assert all(price(x) == distance[x] for x in distance)
    assert [distance[i] for i in (1, 2, 4)] == [5, 1, 1]
    # Raising the lone-root price by a move breaks both incoming inequalities.
    assert {x for x in distance if (x ^ 1) in (2, 4) and 6 > price(x) + 1} == {3, 5}


def test_all_raised_twelve_rows():
    from collections import Counter
    from research.uncomputation.tree_clock_tools.checked import local_raises as cert

    text = (cert.HERE / "raises12.txt").read_text()
    rows, base = cert.parse(text)
    assert cert.generate(text)[1] == (40, 184, 4076, 6, 3106)
    sizes = Counter()
    for key, table in rows.items():
        limits = [int(c, 16) for c in reversed(key)]
        due, _ = cert.quotes(limits, table, base[key])
        sizes[len(due)] += 1
    assert sizes == {0: 14, 32: 20, 411: 6}


def test_incoming_price_mutations():
    import pytest
    from research.uncomputation.tree_clock_tools.checked import local_raises as cert

    text = (cert.HERE / "raises12.txt").read_text()
    marker = "base 69aaa 0 80006023 75796 176"
    assert marker in text
    with pytest.raises(ValueError, match="Predecessor too cheap"):
        cert.generate(text.replace(marker, marker[:-3] + "175"))
    with pytest.raises(KeyError):
        cert.generate(text.replace(marker + "\n", ""))
    with pytest.raises(ValueError, match="Duplicated orbit"):
        cert.generate(text + "lift 69aaa 0 6023 177\n")


def test_raise_export_requires_a_graph(tmp_path):
    exe = tmp_path / "export"
    subprocess.run(["c++", "-std=c++17", "-Wall", "-Wextra", "-Werror",
                    TOOLS / "checked/raised_rows.cpp", "-o", exe], check=True)
    assert subprocess.run([exe, "9", TOOLS / "checked/visit12.txt"],
                          input=b"").returncode == 2


def test_binary_raise_encoding(tmp_path):
    from random import Random
    import pytest
    from research.uncomputation.tree_clock_tools.checked import check_eleven_raises as big
    from research.uncomputation.tree_clock_tools.checked import local_raises as small

    # Compare the cached subtree key to an independent recursion, including
    # a left/right exchange and changes to the very last leaf.
    rng = Random(27)
    boards = [0, 1, 2, 4, 1 << 62, (1 << 63)-1] + [rng.getrandbits(63) for _ in range(80)]
    for w in boards:
        def compact(t):
            return t[0] if len(t) == 1 else (t[0], compact(t[1]), compact(t[2]))
        assert big.orbit(w) == compact(small.shape(w))
    big.branch.cache_clear()
    assert int(big.pack(49142, 188, 32)) == (49142 << 20) + (188 << 10) + 32
    for args in [(0, 0, 1), (1, 1024, 1), (1, 0, 1024), (1, 0, 0)]:
        with pytest.raises(ValueError):
            big.pack(*args)
    export = tmp_path / "rows"
    export.write_text("lift 66999 1 43 189\n")
    with pytest.raises(ValueError, match="Unexpected eleven-place export"):
        big.generate(export, tmp_path)


def test_eleven_ordered_quotes():
    import pytest
    from research.uncomputation.tree_clock_tools.checked import check_eleven_raises as big
    from research.uncomputation.tree_clock_tools.checked import local_raises as small

    # One root, no children. All thirty-two leaf moves are legal and
    # symmetric. The first change cannot cross the occupied board.
    lines = ["lift b 0 1 2\n"] + [
        f"base b 0 {w:x} 17 1\n" for w in small.moves(1)]
    text, counts = big.render("b", lines)
    assert counts == (1, 1, 32, 0, 32, 1)
    assert f"bills [[{big.pack(17, 1, 32)}]]" in text
    with pytest.raises(ValueError, match="Predecessor too cheap"):
        big.render("b", lines[:-1] + [lines[-1].replace("17 1", "17 0")])
    with pytest.raises(KeyError):
        big.render("b", lines[:-1])


def test_full_supply_prices(tmp_path, monkeypatch):
    import pytest
    from research.uncomputation.tree_clock_tools.checked import visit_tables as tables

    for stock, goal, cap in [(11, 369, 251), (12, 344, 227)]:
        path = tmp_path / f"full{stock}.txt"
        rows = (TOOLS / 'checked' / path.name).read_text()
        path.write_text(rows)
        monkeypatch.setattr(tables, "HERE", tmp_path)
        tables.check_output(stock, rows, True)
        proof = tables.direct_source(stock)
        assert f"all_pairs 5 {stock} {goal} menu 30=true" in proof
        assert f"all_pairs 5 {stock} {goal+1} menu 30=false" in proof
        assert f"lower 5 {stock} {cap} menu ->" in proof
        with pytest.raises(ValueError, match="disagrees"):
            tables.check_output(stock, rows.replace("price ", "price 0", 1), True)
        first, rest = rows.split("\n", 1)
        for bad in ["", rest.splitlines()[0], "price 1 97", "price 2 d",
                    "price 5 " + "7" * (stock-1), first + " extra"]:
            path.write_text((bad + "\n" if bad else "") + rest)
            with pytest.raises(ValueError):
                tables.direct_source(stock)
