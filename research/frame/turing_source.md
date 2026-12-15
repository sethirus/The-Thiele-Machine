# What stayed on Turing's tape?

I checked the printed pages of A. M. Turing, [On Computable Numbers, with
an Application to the Entscheidungsproblem](https://doi.org/10.1112/plms/s2-42.1.230),
Proceedings of the London Mathematical Society, second series 42, 230–265.
The [scan](https://github.com/borb-pdf/borb-pdf-corpus/blob/934b44ce50c5367c1ad1880f3be5c36164f4e7c6/pdf/0070.pdf)
was checked on 15 December 2026. Use the page images for the quotations.
The searchable layer even misreads “symbols” on p. 232.

## Which state determines a step?

Section 1, p. 231 describes a finite control, the scanned square,
writing and erasing, and moving one place right or left. Turing calls
the control and scanned symbol a configuration there. His **complete**
configuration on p. 232 includes the tape contents and head position.
That second meaning is the one used for the state in the specification.
Section 2 restricts automatic machines to determined moves. Page 233
allows a configuration with no possible move. A machine can also keep
moving forever while printing only finitely many figures. Both are
circular in Turing's sense. Only the first is stopped in the book.

The book uses a modern choice of coordinates. A head has an integer
address. A missing entry stops. An entry writes one symbol and shifts by
one or stays put. A move alone can copy the scanned symbol back, erasure
writes blank, and successive elementary operations in one printed table
entry can use separate control states. On a blank start only finitely
many squares have been touched after any finite number of steps. This
explains the finite support convention. It does not identify clocks
between different table formats.

## What is permanent?

* Section 1, p. 232 says “It will only be these rough notes which will
  be liable to erasure.”
* Section 2, p. 232 takes the answer on a blank start in the prescribed
  control state from “the subsequence of the symbols printed by it which
  are of the first kind”. These symbols are the figures 0 and 1.
* Section 3, pp. 233–235 gives the first table, uses erasable markers in
  the second example, then explicitly calls writing figures on alternate
  squares a convention. The F squares carry figures. The E squares can
  be cleared.

Read p. 233 down the four rows. Print 0 and move right, move right,
print 1 and move right, move right. Repeat. After each cycle the head
has advanced four squares, so every later cycle uses fresh squares.
That proves the alternating pattern by induction. A table that subsequently
clears a figure would break this convention. It could change the visible
tape without removing a past print from the sequence of printing events.
The model gives no tariff. Assigning zero to unbilled steps is the book's
comparison, and carries no conclusion about the heat of a device.

Run `python research/frame/check_turing_source.py --online` to recheck
the exact scan and page locations using GitHub CLI and Poppler. Without
that flag the replay checks both transcriptions, the first table and the
difference between the two readings. It also runs the Chapter 23 examples.
