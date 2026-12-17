"""Check two paths to one board and the clean seven-level clock reduction."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

if __package__:
    from .certification import build_meter
    from .check_ten import FLOORS, compile_module
    from .make_bounds import trie
    from .nine_slots import sides
else:
    from certification import build_meter
    from check_ten import FLOORS, compile_module
    from make_bounds import trie
    from nine_slots import sides


def distances(graph, limit):
    times = {1: 0}
    queue = [1]
    for origin in queue:
        for dest in graph[origin][2]:
            if graph[dest][0] <= limit and dest not in times:
                queue.append(dest)
                times[dest] = times[origin] + 1
    return times


def labels(graph):
    a, b = distances(graph, 9), distances(graph, 8)
    def least(cap):
        return min(a[i] + b[i] for i in b if graph[i][1] and graph[i][0] <= cap)
    if (least(7), least(8)) != (368, 366):
        raise ValueError("Unexpected common-board price or spare-slot control")
    return a, b


def certificate(work):
    graph, count = sides(work)
    if (len(graph), count) != (16187, 730814):
        raise ValueError("Unexpected graph")
    with (work / 'Match.v').open('w', encoding='utf-8') as out:
        print('Require Import Sides Fold Shared.', file=out)
        for index, values in enumerate(labels(graph)):
            print(f'Definition label{index} : table nat := {trie(values, str)}.', file=out)
        print("""Theorem shared5 : forall i j x,Watch.came 5 9 i x -> Watch.came 5 8 j x ->
 TreeView.top x=true -> TreeView.load x<8 -> 368<=i+j.
Proof.
 apply (shared_bound 5 8 368 g5 label0 label1 l5);vm_compute;reflexivity.
Qed.
Print Assumptions shared5.""", file=out)


def main():
    with TemporaryDirectory(prefix="tree-meeting-") as directory:
        work = Path(directory)
        build_meter(work)
        certificate(work)
        for name, reports in (
            (FLOORS.stem, 8), ("TreeView", 2), ("Fold", 2), ("Fast", 17),
            ("Crossing", 1), ("Recover", 1), ("Watch", 1), ("Exchange", 10),
            ("Eleven", 1), ("Both", 2), ("CleanSeven", 2), ("Meeting", 2),
            ("SevenPrice", 1), ("Shared", 1), ("Sides", 1), ("Match", 1),
            ("Combined", 1),
        ):
            compile_module(work, name, reports, name in {"Sides", "Match"})
        run(["coqchk", "-silent", "-bytecode-compiler", "yes", "Combined"],
            cwd=work, check=True)
    print("Checked the common-board bound 368, the 2789 moves and the reduction "
          "to the separate lower certificates.")


if __name__ == "__main__":
    main()
