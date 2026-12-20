# The thirteen-place table in the kernel

[Slot13.clean_thirteen](checked/Slot13.v) proves that every clean play on
the height-six tree with thirteen places takes at least 667 moves, and
that one takes exactly 667:

```coq
Theorem clean_thirteen : (forall ms, clean13 ms -> 667 <= length ms) /\
                         (exists ms, clean13 ms /\ length ms=667).
```

`clean13 ms` is the same condition as `Final12.clean12` with thirteen
places: a legal play from the empty board that ends with the root alone.
The upper half is the eleven-turn walk, `Thirteen.eleven_turns`.

The lower half rebuilds the `6 13 5 --audit` calculation of
[slot_bound.cpp](slot_bound.cpp) inside Coq. No table is imported.

- [SlotGen](checked/SlotGen.v) builds the distance columns, the extra
  searches, the cards, the arcs and the clipped peak offers in Gallina.
  It is not trusted.
- [SlotJoin](checked/SlotJoin.v), [SlotOffers](checked/SlotOffers.v) and
  [SlotPairs](checked/SlotPairs.v) are proved boolean checkers: each level
  join, every retained offer and its successors, the cheapest price for
  each pair of clipped words, and every compatible pairing.
- [SlotCertify](checked/SlotCertify.v) combines them in one test,
  `certify`, with `certify_ok : certify s k bound ps = true -> bounds ...`
  through `Rounding.rounded_bound`.
- `Slot13.passes13` runs `certify 13 5 667` once.

Two points where the Coq test differs from the C++ search:

- The C++ groups words by a depth that depends on the load before it
  pairs them. `Rounding.keep_cheapest` groups by one uniform excess, so
  the C++ choice cannot be fed to it. The Coq test keeps every available
  pair and proves the pairing step directly, with the same prefix minima.
- The C++ stores only the live peak entries; the Coq tickets are padded
  with zeros. `restored_nth` proves the two read the same values.

`certify` accepts exactly the C++ values at 6/10 (1001), 6/11 (783) and
6/13 (667). On height four with seven places and height five with nine
and thirteen places it proves the C++ bound and rejects each bound plus
one.

## Replay

```sh
python3 research/uncomputation/tree_clock_tools/checked/check_slot13.py
python3 -m pytest -q tests/test_slot_certify.py
```

Compiling Slot13 takes about three hours on one core with a peak of
7.3 GB, almost all in the one computation behind `passes13`. The script
sets `OCAMLRUNPARAM=o=40`; Coq's default setting needs about twice the
memory. It has compiled once, closed under the global context. coqchk
was not run: it would repeat the whole calculation. Pass `--coqchk` to
run it as well.

## Fourteen places and up

Not yet in the kernel. In this form they need more memory than a
15 GB machine has: fourteen places have 33.7 million height-five
positions and 44.4 million offers, against 18.6 million and 14.1 million
at thirteen. The prefix minima are also taken by brute force over all
clipped words: 252 words for five peaks, up to 3,432 for seven. Both
need a different method before fourteen through seventeen places can be
checked this way. The general comparisons CM and CV remain open.
