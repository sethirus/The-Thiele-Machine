# Compile a reversible oracle to a scratch budget

A chain of four AND gates normally leaves four intermediate bits to clean. Run the same calculation with three scratch bits, preserve its five input bits and XOR the answer into an output bit of your choice. From this directory, with Python 3.10 or later:

```sh
python compile_qasm.py chain4.qasm --scratch 3 > clean.qasm
python bench.py --circuits /tmp/thiele-circuits > /tmp/measurements.csv
diff measurements.csv /tmp/measurements.csv
```

The input is OpenQASM 2 with qelib1.inc and the registers data, work, answer in that order. Each intermediate is computed once by X, CX or CCX targeting the next work bit. Controls can use inputs and earlier intermediates. Copy the last intermediate into answer[0] with CX and reverse the forward gates. The output is ordinary OpenQASM. The compiler checks its Boolean polynomials for every input including both initial output values. The coherent circuits permute basis states without relative phase, which also preserves an arbitrary reference coupled to the input.

For up to twelve computed nodes a breadth-first search finds a shortest legal penny schedule for copying the result and clearing all work under the given budgets. Each reversible toggle uses the node's defining gate and requires its parents. A paid lift becomes a reset. The separate `--classical-data --marks 1` contract permits losing a computed scratch value only with computational-basis classical data. For the 29-link chain at five slots, `--scheduler mix` and `--scheduler pennies` lower the checked reach witnesses, then copy and reverse them. First reach and a clean output are different finishing conditions.

| 29-link coherent oracle | Scratch | Logical gates | Logical depth | CX after decomposition | Decomposed depth |
|---|---:|---:|---:|---:|---:|
| Mixing | 5 | 179 | 165 | 1,069 | 1,622 |
| Pennies | 5 | 183 | 160 | 1,093 | 1,512 |
| Midpoint | 6 | 359 | 358 | 2,149 | 3,321 |
| Bennett store-all | 29 | 59 | 59 | 349 | 526 |
| Published Unqomp | 29 | 59 | 59 | 175 | 299 |

The output and 30 data qubits are additional. All five runs use zero resets. Mixing saves four logical gates at the five-slot cap. Disjoint gates can run together and the penny circuit has the smaller depth. Unqomp spends more scratch and uses fewer gates. No hardware timing or energy was measured. The complete CSVs include the seven-node tree and both smaller chains. [Registered comparison](benchmark-protocol.md) · [Logical counts](measurements.csv) · [Common-basis comparison](unqomp.csv)

To repeat the external comparison, clone eth-sri/Unqomp at 9d7e885af1ebfdeab7e8059d13149aadeed8a6d6. In a Python 3.8.20 environment install pip 24.0, setuptools 57.5.0, numpy 1.19.1, networkx 2.5, decorator 4.4.2 and qiskit-terra 0.15.2 (the circuit API in Qiskit 0.22). Run the command below with that interpreter. It applies the published implementation to each forward circuit, checks the exact output permutation and input-dependent phases including relative-phase Toffolis, and decomposes every coherent circuit to U1/U2/U3/CX with optimization level zero and seed one. All-to-all connectivity is assumed.

```sh
PYTHONPATH=/path/to/Unqomp python compare_unqomp.py /tmp/thiele-circuits > /tmp/unqomp.csv
diff unqomp.csv /tmp/unqomp.csv
```

[Branching experiments](branching-results.md) compare clean finishes on binary trees and compile a four-bit carry-lookahead adder under fixed scratch budgets.

[Exact tree clocks](tree-clock.md) give the least moves to reach and to clean the root of complete binary trees up to height six, from an exact search over boards, and compare them with the known constructions.

[Room, time and marks on trees](tree_marks/README.md) adds paid lifts: exact trade-offs to height six, proved bounds including the exact one-mark clean, and block laws checked on every computed row.

[Algebra against pennies](algebraic/README.md) measures erasures and operations for Ben-Or and Cleve's and Cook and Mertz's catalytic tree evaluation beside exact penny plays with marks. Below every penny room the algebra computes with no erasures, at a cost in time. [On chains](algebraic/chains/README.md) it escapes the chain law too, for any fixed number of values, at a time exponent that grows with the value's width.

[Toll plus forgetting](decomposition.md) asks whether the least erasure of a run splits into the toll of the settled answer plus a forgetting cost of room and time. It does, exactly, but the forgetting term is not the clean cost: with unlimited time the strip needs zero marks on a free reach, otherwise the reach price plus one mark for the way back. The latter holds in minimum room on complete binary trees at heights 5–43, 67 and 68. With the input in the room the law is proved too, and at intermediate times the Coq proof derives the exact strip clock from the two price lists. [Remaining proof and publication work](../../PROJECT_INDEX.md#tier-1).

## Replay the registered comparison

Use a separate Python 3.8.20 environment for the historical baseline. These commands start at the repository root and use a temporary directory. The main compiler and its tests still use the current project interpreter.

```sh
python -m pip install uv==0.8.22
lab=$(mktemp -d)
bash research/uncomputation/prepare_baseline.sh "$lab"
export UNQOMP_REPO="$lab/Unqomp" UNQOMP_PYTHON="$lab/py38/bin/python"
python research/uncomputation/replay_compiler.py
```

The replay reads the package directly from the named Git commit, checks its tree hash and the interpreter versions, and builds the circuits in a fresh directory. Keep the two exported variables available for the completion register. Missing baseline tools stop the replay.

* For each of the 15 logical circuits the target is the AND of all the data bits, XORed into the answer. The replay checks that polynomial directly, including the input and scratch wires. It counts each reset, including the three paid lifts under the classical contract. Those three circuits are excluded from the coherent comparison.
* The common-basis table has 16 rows. Twelve are coherent schedules and four use the published compiler. The comparison checks the logical output and relative phase before counting decomposed gates. The five-slot saving of four gates costs five extra logical layers for these schedules. No circuit here beats the published compiler on all measures.
* The four-bit adder replay tries one through five scratch wires. It checks all 8,192 input and answer assignments for the emitted schedules and compares their signatures to the pinned compiler's output. At three scratch wires both schedules reach 39 gates at depth 25. Unqomp uses four scratch wires and 39 gates at depth 26, with 112 CX gates after decomposition against 184. See [the fixed network and limits of the comparison](branching-results.md).
