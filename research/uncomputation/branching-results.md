# One mixed scratch register on trees and a four-bit adder

## Leave just the root

Start with empty registers. In one tick, toggle a node's label in one register when each of its parents appears alone in a different register from the destination. A leaf has no prerequisites. A penny register holds one label and an ordinary penny board has at most one penny per node. The mixing experiment permits one register to hold two labels under XOR. All other registers hold at most one. A wipe clears an entire nonempty register in one tick and spends one mark. First reach means seeing the target alone in some register. A clean finish leaves it as the only occupied register. There is no separate output wire in this experiment.

| Graph | Slots | Marks | First reach, pennies / mixing | Clean, pennies / mixing |
|---|---:|---:|---:|---:|
| Height 2 tree | 4 | 0 | 10 / 10 | impossible / impossible |
| Height 2 tree | 4 | 1 | 10 / 10 | 15 / 15 |
| Height 2 tree | 5 | 0 | 9 / 9 | 17 / 17 |
| Height 2 tree | 5 | 1 | 9 / 9 | 13 / 13 |
| Height 3 pyramid | 5 | 0 | 17 / 17 | impossible / impossible |
| Height 3 pyramid | 5 | 1 | 15 / 15 | 27 / 27 |
| Seven-node tree followed by two links | 4 | 1 | 14 / 14 | impossible / 25 |
| Seven-node tree followed by three links | 4 | 1 | 16 / 16 | impossible / 27 |
| Height 3 tree | 5 | 0 | 29 / 29 | impossible / impossible |
| Height 3 tree | 5 | 1 | 25 / 25 | 41 / 41 |
| Height 3 tree | 6 | 0 | 24 / 24 | 53 / 51 |
| Height 4 tree | 7 | 0 | — | 155 / at most 153 |
| Height 5 tree | 8 | 0 | — | 429 / at most 427 |

The small search visits boards in increasing distance from the empty start. Its key includes marks spent. Sorting the registers is exact because every move remains legal after renaming them. First arrival gives the shortest distance. Running out of boards excludes a finish. A separate replay checks each recovered clean play on numbered registers.

For the two larger trees, the penny search grows complete layers from the empty and root-only boards. A zero-mark toggle can always be undone. Swapping two whole child subtrees preserves legal moves and fixes both endpoints, so we can keep one representative per symmetry class. The shortest orbit path lifts to a numbered play by choosing a legal successor in each successive class. The mixing search then holds the untouched pennies fixed and looks for a shorter segment of that play using one pair. Replaying the full replacement establishes an upper bound. A still shorter mixed play could exist.

The height-three example identifies exactly what improved. Both machines see the root at tick 24. If handed a separate output bit, either can copy then reverse in 49 ticks. The 53 versus 51 comparison buys a clean root *inside the six working registers*. A tail is unnecessary for this separation. The table supplies no criterion for all graphs or all room budgets.

### What can the solver safely forget?

Put two pennies on leaves with the same parent. Now move one to a different branch. The count is still two and the root is still empty. In the first position you can immediately put a penny on their parent. In the second that move is refused. Keeping only the count and the root flag would lose a distinction the search needs.

Exchanging entire left and right branches is different. The exchange carries each legal move to a legal move with the same cost. It fixes the empty start and the clean-root goal. Every path has a matching path of the same length in the reflected tree. This comparison permits renaming corresponding moves. An operator asking for a specific numbered leaf could distinguish the two positions. The search recovers a path on the numbered board by lifting one move at a time.

To measure the effect, run the same bidirectional search twice, with and without child-swap canonicalization. The count below is the sum of entries in the two visited maps at the first meeting. It measures search records, not bytes of RAM. The symmetry reduction was already present; the comparison switches it off for the baseline.

| Tree height | Slots | Records with numbered boards | Records with mirror classes | Shortest clean finish in both |
|---|---:|---:|---:|---:|
| 3 | 6 | 9,212 | 540 | 53 |
| 4 | 7 | 2,564,375 | 14,094 | 155 |

After building the C++ program below, run `/tmp/tree-penny-path 4 7 --compare` to repeat the larger comparison.

### Replay two of the separations by hand

Number the small tree from its leaves, one level at a time, left to right, starting at 1. Append any chain labels after the root. Letters name physical slots. For example, D9 toggles label 9 in slot D and C- wipes slot C.

The nine-node hybrid finishes in these 25 moves:

```text
A1 B2 C3 D5 A1 A4 B2 B6 C3 C7 A4 A8 D9
A8 A1 C- C2 D5 A1 A3 C2 C4 B6 A3 C4
```

At D9 the tail predecessor 8 is alone in A. Slot D already holds 5, so it now holds the mixture of 5 and 9. The play spends its mark on C, which holds 7. At D5 both children of 5 are available, 1 in A and 2 in C. Canceling 5 leaves 9 alone in D. The remaining moves give back three blank registers.

The 15-node pure tree finishes in these 51 zero-mark moves:

```text
A1 B2 C3 D4 E5 F9 A1 A6 B2 B11 E5 E10 A6 A13 E7 E10 C3
C8 D4 D12 E7 E14 F15 E14 E7 D12 D1 E7 E2 C8 C3 F9 B9
D1 D5 E2 E6 B11 D4 D5 E6 E10 A1 A13 E2 E10 C3 D4 B9 A1 E2
```

## Add two four-bit numbers

Keep the eight input bits read-only. XOR the full five-bit sum into five output wires in any starting state and return all borrowed wires blank. Divide the inputs into low and high two-bit blocks. Each block generates a carry when its two inputs sum to at least four within the block. The high block propagates an incoming carry when both high bit positions propagate. So the final carry is the high block's generate bit XOR the product of its propagate bit and the low block's generate bit. Generate and propagate cannot both hold for the same block. Both schedules use the same five named scratch quantities, the same gate expansion, and zero resets.

| Scheduler | Scratch budget | Logical gates | Logical depth of emitted circuit | CX after decomposition | Decomposed depth |
|---|---:|---:|---:|---:|---:|
| Pennies | 2 | 41 | 29 | 196 | 252 |
| Mixing allowed | 2 | 41 | 30 | 196 | 260 |
| Pennies | 3 | 39 | 25 | 184 | 210 |
| Mixing allowed | 3 | 39 | 25 | 184 | 210 |
| Pinned Unqomp, scratch allocated by its compiler | 4 | 39 | 26 | 112 | 189 |

Dijkstra's algorithm minimizes logical gates among schedules that toggle the specified scratch quantities as complete units. It prices a toggle by the number of CX or CCX gates in its expansion. The output contributions have a fixed cost and commute with later scratch updates because outputs never control a gate. We emit each on its first opportunity. All five scratch quantities must appear and disappear. Their toggle prices sum to 12, so the 15 fixed output gates and two toggles per quantity already require at least 39 gates. Three slots attain this floor. One slot cannot run this network. The measured depths come from individual gate-minimal witnesses. With two slots the mixing scheduler can also use the 29-layer penny circuit.

The arithmetic check evaluates all 8192 combinations of input and initial output and verifies every scratch wire ends blank. CX and CCX permute these basis states with no relative phases. The separate Unqomp check compares output polynomials and relative phases, including Unqomp's relative-phase gates. The common decomposition uses all-to-all connectivity, the U1/U2/U3/CX basis and optimization level zero. These are logical circuits. Other adder designs may borrow inputs, use the output as workspace or choose different intermediate functions. An advantage on hardware would require its own measurement.

## Reproduce

Run in this directory with Python 3.10+ and a C++17 compiler.

```sh
python branch_boards.py
c++ -std=c++17 -O3 tree_penny_path.cpp -o /tmp/tree-penny-path
/tmp/tree-penny-path 4 7 > /tmp/penny-h4.txt
/tmp/tree-penny-path 5 8 > /tmp/penny-h5.txt
python tree_mixture_path.py 4 7 /tmp/penny-h4.txt --witness /tmp/mixed-h4.txt
python tree_mixture_path.py 5 8 /tmp/penny-h5.txt --witness /tmp/mixed-h5.txt
python carry_lookahead.py --circuits /tmp/carry-four
```

The larger witness files have one move per line. The first number is the destination register's previous label mask. The second is the zero-based label to toggle, with tree nodes numbered in preorder. Empty rows are interchangeable. For the external comparison use the Python 3.8 environment and pinned Unqomp version in the [compiler instructions](README.md).

```sh
PYTHONPATH=/path/to/Unqomp python carry_unqomp.py /tmp/carry-four
```
