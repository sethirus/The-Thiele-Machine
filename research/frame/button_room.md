# How long will the desk last?

[Chapter 21 and the math specification share this proof](../../monograph/button_room.tex).
Claim 92d extends the single CLOSE button in 92a to any finite set of fixed
deterministic instructions. The machine must realize the whole inside state
after every permitted prefix through the deadline. All words are permitted.
Every start uses the same blank. A wheel setting is persistent. A ticket
is discarded immediately. The instruction to undo is known. A limit of
two old whole states per new whole state allows a bit to be lost on each
press. The number of rises and the instruction price remain separate.

The cost here is the number of settings in the smallest outside memory.
The time is the number of promised presses. There is no charge in this
model for building or executing a permutation. There is no requirement
to clear the wheel on return. Letting the circuit change with the tick
would supply an extra clock. Requiring only the displayed lid would let
us discard part of the inside machine.

## Try a machine

Run from the repository root with Python 3.8 or later.

```sh
python research/frame/button_room.py
```

For a different machine, list the destination of each state in order,
starting with state zero. Here the first instruction clears a bit and the
second exchanges zero and one. Either state can be the start.

```python
from research.frame.button_room import Desk

m = Desk(2, frozenset({0, 1}), ((0, 0), (1, 0)), (1, 1))
print(list(m.rows(3)))
print(m.minimum(3), m.lifetime(4))
width, tables = m.wire(3)
print(tables[0][1, 0])
```

The rows are (1,1), (2,1), (3,2), (5,3). Four wheel settings last two
presses. Five suffice for three. The exchange can move the crowd back to
the other side before another clearing. This example illustrates the
general counting rule. A reversible exchange rules out a permanent rise
on the two inside states.

The last lookup gives the new state, new wheel setting and discarded
ticket for button zero applied to state one with the blank wheel.
Each call to `wire` builds all entries, including those beyond the
promise. Use `minimum` to skip materializing a large table. The counting
loop uses one integer per inside state for each of three working rows
and takes one pass over all instruction entries per round. Integer sizes
can grow with the deadline. For a fixed wheel size, `lifetime` returns
`None` when the row stabilizes. Growth while everything fits can occur
at most `nW - |D|` times, since the row sum increases.

## Replay

Use the project's Coq and Lean environments with the locked mathlib
dependencies available. Run the following from the root.

```sh
python research/frame/check_button_room.py
python -m pytest -q tests/test_button_room.py tests/test_book_ledger.py
```

* [Lean](OutsideRoom.lean) proves the lower bound, the extension of old
  wires, the exact existence criterion and all six profiles of the two
  four-place desks for every deadline. The tagged map must be injective
  on the entire product, including places outside the promise.
* [Coq](ButtonLaw.v) uses the kernel's actual `ax_thiele`. It proves
  strict growth in whole places for a lossless implementation and checks
  the two desks are Thiele machines with identical readings and bills
  for matching initial readings and any common instruction word. The
  runner also invokes coqchk.
* [Tests](../../tests/test_button_room.py) compare feasibility by direct
  search over whole maps for two states, two buttons, every nonempty
  start set, one or two tickets independently, deadlines zero through
  three and one or two settings. They also check the generated tables,
  including the two ten-press desks. The executable constructor is
  tested separately from the mathematical existence proof.
