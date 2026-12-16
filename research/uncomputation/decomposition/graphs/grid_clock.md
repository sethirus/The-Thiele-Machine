# Two finishes on the triangle and square

This checks the grid part of the specification's remark on the wider
searches. Keep every site labelled. With no marks, a move toggles one
site whose predecessors are present. A visit can leave other sites
occupied. A clean finish leaves only the last site occupied.

| Shape | Places | Reachable boards | First visit | First clean finish |
|---|---:|---:|---:|---:|
| Triangle of height five | 7 | 97,675 | impossible | impossible |
| | 8 | 365,127 | 36 | 105 |
| Triangle of height six | 8 | 2,324,530 | impossible | impossible |
| | 9 | 7,574,451 | 55 | impossible |
| | 10 | 23,704,374 | 46 | 99 |
| Square of side six | 9 | 26,320,860 | impossible | impossible |
| | 10 | 162,893,774 | 112 | impossible |
| | 11 | 735,600,887 | 83 | 187 |

The search starts empty and visits the whole connected component by
breadth first search. If a board has k occupied sites numbered
x₁ < … < xₖ from zero, give it the index

    sum over j < k of choose(n,j) + sum over i = 1..k of choose(xᵢ,i).

The first sum skips all smaller loads. Among k-subsets, there are
choose(xₖ,k) with smaller maximum. Remove the common maximum and
repeat. This proves the index is a bijection, so two boards cannot
accidentally share a distance entry.

The program keeps one byte per possible board. Zero means unseen.
Otherwise store one plus the distance modulo three. Adjacent distances
differ by exactly one since a toggle changes parity and is reversible.
Hence the previous layer and the next have different colors. From an
endpoint the program follows the previous color back to empty, then
prints the toggles in forward order. The Python replay recomputes all
dependencies by coordinates, checks every witness and compares both
distances and component sizes against [the 50 recorded rows](grid_counts.txt).
Each row gives sites, places, reachable boards, visit ticks and clean
ticks. A minus one means no such board in the entire component.

Run `python3 research/uncomputation/decomposition/graphs/grid_clock.py`
for all rows. The [tests](../../../../tests/test_grid_clocks.py) compare
small rows with a separate search using sets. They also check the
unlimited-mark construction at every stock from the stated threshold
to the entire board, and every dependency order for the required
vertices of the forty random graphs in the chapter. Those constructions
use a different rule for lifting. The table above always uses zero marks.

The grid calculation supplies no minimum-space citation for arbitrary
heights and no proof about running times on the complete binary tree.
