"""Produce proposed graph prices. The kernel checks the selected schedules separately."""
from heapq import heapify, heappop, heappush
from pathlib import Path

if __package__:
    from .local_raises import stages
    from .make_bounds import trie
else:
    from local_raises import stages
    from make_bounds import trie


def tables(graph, stock, limits):
    """Cap unreachable prices at the same finite cap as visit_search.cpp."""
    if not limits or any(b <= 0 or b > a for a, b in zip([stock, *limits], limits)):
        raise ValueError("Expected nonincreasing positive supply")
    if graph[1][0] != 0:
        raise ValueError("Card 1 must be empty")
    rows = []
    old = {1: 0}
    for level, cap in reversed(stages(limits, stock)[:-1]):
        dist = {i: old.get(i, 1000) if row[0] <= level else 1000
                for i, row in graph.items()}
        todo = [(d, i) for i, d in dist.items() if d < 1000]
        heapify(todo)
        while todo:
            d, i = heappop(todo)
            if dist[i] != d:
                continue
            for j in graph[i][2]:
                if graph[j][0] <= cap and dist[j] > d + 1:
                    dist[j] = d + 1
                    heappush(todo, (d + 1, j))
        rows.append(dist)
        old = dist
    return rows[::-1]


def render(graph, name):
    """Use the very schedule that generated the ordered request list."""
    limits = [int(x, 16) for x in name[1:][::-1]]
    if not name.startswith("D") or not limits:
        raise ValueError(name)
    tickets = [line.split() for line in Path(__file__).with_name("visit11.txt").read_text().splitlines()
               if line.startswith("price ")]
    matches = [int(price) for _, price, key in tickets if name == "D" + key]
    if len(matches) != 1 or matches[0] <= 0:
        raise ValueError("Expected one positive price for " + name)
    data = tables(graph, 11, limits)
    definitions = []
    cases = []
    for k, d in enumerate(data):
        terms = trie(d, lambda x: str(x) + "%N")
        definitions.append(f"Definition price{k} : table N := {terms}.")
        cases.append(f"| {k} => price{k}")
    return f"""From Coq Require Import List NArith.
Require Import Fold LocalRaises Sides11 Address11 CardDistances CardQuotes FinishCards.
Require Locations11 {name}.
Import CardDistances.CardDistances.
{chr(10).join(definitions)}
Definition tariff : prices := fun k=>match k with
{chr(10).join(cases)}
| _ => End end.
Definition plan := Bundle.tests {name}.task.
Example graph_check : checks g5 {len(graph)+1}%positive tariff 11 plan=true.
Proof. vm_compute. reflexivity. Qed.
Definition graph_bound := sound _ _ _ _ _ graph_check.
Example claims : CardQuotes.covered g5 tariff (snd {name}.task)
 (obligations {name}.task)=true.
Proof. vm_compute. reflexivity. Qed.
Definition quoted := CardQuotes.certify _ _ _ _ claims.
Definition target := ({matches[0]},fst (fst {name}.task)).
Definition extra := LocalCosts.charge (Bundle.table {name}.task).
Example endpoints : Endpoints.ends 5 g5 code5 tariff extra target=true.
Proof. vm_compute. reflexivity. Qed.
Definition certificate rank := Endpoints.certify 5 11 g5 code5 tariff extra _ rank target
 named5 endpoints graph_bound
 (Address11.corrections {name}.task {name}.enough Locations11.location{name} _ _ _ quoted).
Print Assumptions certificate.
Print Assumptions graph_bound.
Print Assumptions quoted.
"""


def compare(graph, stock, lines):
    """Check every exported predecessor before any run-length or symmetry filtering."""
    from itertools import groupby
    total = 0
    seen = set()
    for key, block in groupby(lines, lambda line: line.split()[1]):
        if key in seen:
            raise ValueError("Duplicated schedule")
        seen.add(key)
        result = tables(graph, stock, [int(x, 16) for x in reversed(key)])
        for line in block:
            kind, _, k, _, *fields = line.split()
            if kind == "lift":
                continue
            if kind != "base" or len(fields) != 2 or not 0 <= int(k) < len(result):
                raise ValueError(line)
            address, quoted = map(int, fields)
            actual = result[int(k)][address]
            if actual != quoted:
                raise ValueError((key, k, address, quoted, actual))
            total += 1
    return len(seen), total


def read_graph(cards):
    """Skip the five binary join tables and read the final adjacency list."""
    from struct import unpack

    def number():
        return unpack("=I", cards.read(4))[0]

    for _ in range(5):
        cards.seek(16 * number(), 1)
    graph = {}
    for _ in range(number()):
        i, load, root, count = unpack("=IIII", cards.read(16))
        graph[i] = load, root, unpack(f"={count}I", cards.read(4 * count))
    if cards.read(1):
        raise ValueError("Trailing bytes in graph")
    return graph


def check_exports(stock, cards, rows):
    from hashlib import sha256

    digests = {
        11: ("5125973b049d16219a11299c360afde40310604f1c467eb06666baef5d0a6812",
             "4400e2472806cf38a28e43fb53f01cbcb16bc68e07ac7f7fab4f5518a55c3b3d"),
        12: ("b540ae5f73e74745caf6e1f8cbbc8e9c113e7ae3ec45fce0bcaa39baa3e0c953",
             "5bfd88b5cd6c69e43a14f2579436fc827724f6929d00adc8c6bd8da4bdbcf645"),
    }
    for path, expected in zip((cards, rows), digests[stock]):
        h = sha256()
        with path.open("rb") as source:
            for chunk in iter(lambda: source.read(1 << 20), b""):
                h.update(chunk)
        if h.hexdigest() != expected:
            raise ValueError(f"Wrong export for stock {stock} at {path}")


def replay(stock, cards, rows):
    check_exports(stock, cards, rows)
    with cards.open("rb") as src:
        graph = read_graph(src)
    with rows.open() as src:
        counts = len(graph), *compare(graph, stock, src)
    if counts != {11: (66543, 66, 5577054), 12: (111788, 40, 4082)}[stock]:
        raise ValueError(counts)
    print(f"{stock} places, {counts[0]} cards, {counts[1]} schedules, {counts[2]} prices checked.")


if __name__ == "__main__":
    from argparse import ArgumentParser
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("stock", choices=(11, 12), type=int)
    cli.add_argument("cards", type=Path)
    cli.add_argument("rows", type=Path)
    args = cli.parse_args()
    replay(args.stock, args.cards, args.rows)
