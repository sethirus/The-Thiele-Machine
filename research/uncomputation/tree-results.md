# Tree-shaped oracles at a chosen number of scratch qubits

A tree-shaped oracle computes every internal value from two child values with an irreversible gate, then copies the root out. Merkle-style hash trees and other trees of compression functions have this shape. Every computed value needs scratch, and all scratch must end at zero. With fewer scratch slots than values, some values have to be uncomputed and recomputed later. That is the reversible pebble game on a complete binary tree.

`tree_schedule.py` writes the schedule instead of searching for it. The oracle is a forward play that reaches the root, one copy, and the same play backwards.

- `oracle_play(h, S)` works for any number of slots S from the least possible upward. The least is h − 1 + d(h + 1) slots for a tree of height h with no resets (Kráľovič; Chan, Lauria, Nordström and Vinyals). The planner reaches it at every height tested, 1 to 9.
- The play is the shortest in a family built over the right spine. It holds the left branches, each cleaned to its root or kept whole. It places a foot, then climbs, either by the optimal chain recursion or by splitting at a spine node. The tables have polynomially many entries in h and S, and the play is written node by node.
- `improve` then shortens the play by exact search on windows touching at most 20 nodes. The compiler applies it up to 63 nodes.
- `clnv(h)` and `plan(h, S)` give the clean version, which ends holding the root alone. That is the objective of [room_time_erasure.tex](../papers/room_time_erasure.tex), "Clean time at minimum unmarked space": `clnv(h)` emits its play in exactly t(h) moves.

Every play is replayed move by move before use. `compile_qasm.py` picks this scheduler automatically for complete binary trees with more than twelve nodes, or with `--scheduler tree`. It lowers the play to OpenQASM, checks the Boolean polynomial of every output, and checks that every scratch wire returns to zero.

```sh
python tree_schedule.py --height 9      # clean plays, each replayed
python -c "from bench import fixture; print(fixture('tree', 31).qasm())" > tree31.qasm
python compile_qasm.py tree31.qasm --scratch 6 > tree31-6.qasm
```

## Results

The node gates in each circuit are twice the forward moves; one copy is extra. A dash means no figure was computed.

| Height | Nodes | Scratch | Forward moves | Exact least reach | Node gates | Reqomp scratch | Reqomp Toffolis |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 7 | 4 | 11 | 10 | 22 | 7 | 14 |
| 3 | 15 | 5 | 29 | 29 | 58 | 15 | 30 |
| 3 | 15 | 6 | 26 | 24 | 52 | — | — |
| 4 | 31 | 6 | 84 | 84 | 168 | 31 | 62 |
| 4 | 31 | 7 | 73 | 63 | 146 | — | — |
| 4 | 31 | 8 | 68 | — | 136 | 31 | 62 |
| 5 | 63 | 8 | 212 | — | 424 | 63 | 126 |
| 6 | 127 | 9 | 689 | — | 1,378 | 127 | 254 |
| 7 | 255 | 10 | 2,066 | — | 4,132 | 255 | 510 |
| 8 | 511 | 11 | 6,199 | — | 12,398 | — | — |
| 9 | 1,023 | 12 | 18,594 | — | 37,188 | — | — |

The first row of each height is at the least possible scratch. Exact least reach is from breadth-first search over every board with at most that many held values. Reqomp is the published implementation (eth-sri/Reqomp at fd2256e), run by [compare_reqomp.py](compare_reqomp.py) and asked for the same scratch; its output is in [reqomp.csv](reqomp.csv). Each row was checked by replay, and each compiled circuit up to height 7 by its polynomials.

## What this shows

- **Reqomp cannot meet a scratch budget on a tree.** Its budgeted strategy covers only chain-shaped dependencies. On a tree it prints "did not have a linear dependency, falling back to lazy" and keeps one qubit per node, whatever budget is asked. Asked for 6 qubits on the 31-node tree, it used 31. The planner meets every budget down to the proved minimum. In exchange it uses more gates: 168 against 62 at height 4, and 37,188 against 2,046 at height 9, where it uses 12 qubits instead of 1,023.
- **The planner is optimal at the least scratch for heights 3 and 4**, and within one move at height 2. Away from the least scratch it can be 8–16% above the optimum (26 against 24, 73 against 63), and the table prints the gap.
- **On chains both tools agree.** For the 31-node chain at 6, 7, 8 and 9 qubits, Reqomp's Toffoli counts (152, 122, 108, 106) equal twice `chain_reach` here. Both use the optimal chain recursion.

## What it doesn't show

- **If the node function is associative, don't use a tree.** An AND, OR or XOR tree can be rewritten as a chain, and the chain is far cheaper at the same scratch: 14,960 node gates against 37,188 at height 9 with 12 qubits. Reqomp handles that chain exactly. The fixture is an AND tree only because its polynomial check is exact and cheap. A multi-controlled X has much better dedicated constructions still (Barenco et al.; Gidney; Khattar and Gidney). The planner is for trees whose shape is fixed by the computation, such as a tree of k-bit compression functions. There each slot is a k-qubit register and each move is one evaluation of the function.
- **Reqomp is the only tool compared.** SAT-based pebbling (Meuli et al. 2019; Quist and Laarman) and the dynamic program of Ueda (arXiv 2612.00850) also take a budget and were not run. SAT is exact but exponential; it would be the right check on the gaps above for heights 4 and 5.
- Gate counts are logical. Reqomp emits relative-phase Toffolis for computed-then-uncomputed values, and the same substitution applies here; no decomposition, depth or hardware run was compared.
