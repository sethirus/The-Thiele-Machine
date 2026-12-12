# The tower

A small engine in which finished work shuts into a point, and nothing above may move until what it stands on has shut. It is a build system with receipts and a gate that cannot be skipped. This folder holds the engine and this repository's own checks run on it.

## The rules

1. **Point.** A point has a name, a level, the things it stands on (inputs, and points on lower levels) and a check. It is open, or shut with a receipt. The receipt records what it stood on and at which editions, the value produced, the price charged, and a digest of all of that. A receipt is never altered.
2. **Gate.** A point's check may run only when everything it stands on is shut for the editions as they are now. An attempt made too early is refused, changes nothing, and is still charged.
3. **Editions.** Writing an input makes a new edition. Each point declares how it pays for change, one of chapter sixteen's four doors: by value (the default), fresh editions with a budget, a box that comes down, or a counter that wraps. The last can give wrong answers and is refused unless asked for by name.
4. **Bill.** Every attempt costs the point's price, charged to its level. The engine counts attempts, raises, refusals and failures on each level.
5. **Seen from above.** A point above receives only the value in the receipt below it.
6. **Report.** A claim on a point that is not shut for the editions as they are now is refused and names everything open under it.
7. **Buckets.** A point may be keyed by a named bucket in place of content. A move may claim to keep a bucket and hands over a guard, a cheap check of that claim for this very move. If the guard passes, the points on that bucket stay shut. If it fails, or the move makes no claim, they come down. A claim with no guard is ignored unless the engine is told to believe claims, and a false claim believed gives a stale answer.

## Run it

```sh
make tower                                    # this repository's checks as one tower
python3 tower/examples/three_levels.py        # the gate, the bill and a change, on two small inputs
python3 tower/examples/buckets.py             # a cup on a bucket against a table keyed by content
python3 -m pytest tests/test_tower.py -q      # the rules as tests
```

`make tower` holds 98 points on six levels: at the bottom each file in `monograph/checks/` that needs nothing built, and the kernel build; then the check files that import the built tree, each standing on the kernel build, and the book and spec building with no Overfull lines; the ledger against the proof map, and the auditor; the book's checks; the rest of the test suite; and at the top "the repo holds", which can be claimed only when everything under it is shut for the files as they are. It runs from a fresh clone with nothing built. Receipts are kept under `build/tower/`. Each proof file is keyed by its text with comments taken out, and that text is what gets compiled, so an edit to comments alone leaves its point shut. `--raw` keys by exact text.

## What it is and is not

- Other tools skip work that has settled, and many key by content. What this adds is the gate, the refusal that is charged, the declared door, the guard on a claim, the bill, and no claim without a shut point.
- It computes nothing an ordinary program could not. Its tests are the rules above run as properties.
- The engine does not find out what a move keeps. The builder names the bucket and supplies the guard.
- A check is trusted to read only what it declares. Receipts are plain files, and nothing here stops someone editing them from outside.
- That a proof file compiles with its comments in place, given that it compiles with them taken out, rests on comments meaning nothing to Coq. The commit hook and the test suite compile the files as they are.

The rules come from the book: the four doors and "Standing on the box" in chapter sixteen, established records in chapter eight, and buckets in chapters ten and twelve.
