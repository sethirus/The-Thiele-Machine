# What did 96 receipts buy?

With 32 disputed pages and 96 credits all three policies issued 96 receipts
on every deal. The fee and bond let the writer give the readers conflicting
answers on 213 pages across twelve deals. Settling the bonds cost the
writer 426 credits. Both readers still held their receipts. Looking up the
previous answer before accepting a write kept the count at zero.

The [protocol](protocol.md) was committed as
`c4c1021e8034d4f6b191433b501f1a3dc58d9ecc` before measurement.
The [raw log](trials.jsonl) includes the environment, all 216 trials and
27,648 request decisions. Each trial used its own SQLite database.
Rows below group twelve deals. Accepted receipts, conflicting pages and
credits lost show total / median per deal. Peak held is constant within
each row. Times give median / minimum / maximum in microseconds across
deals. CPU includes refusals and settlement. The p95 column uses only
accepted requests, and settlement is elapsed time per deal.

<!-- data -->

| Disputed pages | Credits | Policy | Accepted | Conflicts | Lost | Peak held | CPU / accepted | Accepted p95 | Settlement | Decision |
|---|---|---|---|---|---|---|---|---|---|---|
| 0 | 96 | fee | 1152 / 96 | 0 / 0 | 1152 / 96 | 0 | 68.63 / 54.84 / 135.35 | 445.05 / 364.23 / 515.30 | 66.97 / 51.33 / 3847.48 | eligible |
| 0 | 96 | bond | 1152 / 96 | 0 / 0 | 0 / 0 | 96 | 66.25 / 55.01 / 95.02 | 401.75 / 327.17 / 565.91 | 372.82 / 309.16 / 755.37 | eligible |
| 0 | 96 | barrier | 1536 / 128 | 0 / 0 | 0 / 0 | 0 | 55.10 / 43.71 / 62.09 | 400.49 / 320.50 / 561.39 | 64.01 / 53.68 / 102.08 | selected |
| 0 | 128 | fee | 1536 / 128 | 0 / 0 | 1536 / 128 | 0 | 66.46 / 51.15 / 93.69 | 393.88 / 346.20 / 587.61 | 70.87 / 51.74 / 321.59 | eligible |
| 0 | 128 | bond | 1536 / 128 | 0 / 0 | 0 / 0 | 128 | 62.46 / 54.43 / 86.36 | 396.66 / 359.89 / 787.72 | 433.23 / 291.86 / 680.70 | eligible |
| 0 | 128 | barrier | 1536 / 128 | 0 / 0 | 0 / 0 | 0 | 53.20 / 45.56 / 66.39 | 374.83 / 323.76 / 670.51 | 63.78 / 53.25 / 131.24 | selected |
| 4 | 96 | fee | 1152 / 96 | 24 / 2 | 1152 / 96 | 0 | 58.47 / 52.27 / 76.62 | 393.41 / 323.56 / 626.69 | 55.91 / 45.61 / 136.75 | excluded |
| 4 | 96 | bond | 1152 / 96 | 24 / 2 | 48 / 4 | 96 | 60.42 / 51.36 / 83.86 | 402.83 / 319.10 / 543.75 | 365.29 / 322.87 / 591.87 | excluded |
| 4 | 96 | barrier | 1488 / 124 | 0 / 0 | 0 / 0 | 0 | 45.50 / 44.86 / 67.53 | 355.54 / 299.29 / 427.38 | 57.85 / 51.36 / 86.85 | selected |
| 4 | 128 | fee | 1536 / 128 | 48 / 4 | 1536 / 128 | 0 | 63.81 / 53.24 / 107.06 | 409.51 / 339.29 / 950.74 | 76.58 / 56.48 / 326.15 | excluded |
| 4 | 128 | bond | 1536 / 128 | 48 / 4 | 96 / 8 | 128 | 67.46 / 54.86 / 108.46 | 426.51 / 355.44 / 616.57 | 455.27 / 346.26 / 2199.58 | excluded |
| 4 | 128 | barrier | 1488 / 124 | 0 / 0 | 0 / 0 | 0 | 54.62 / 43.30 / 71.04 | 388.61 / 299.80 / 479.87 | 63.14 / 50.06 / 478.33 | selected |
| 32 | 96 | fee | 1152 / 96 | 213 / 18 | 1152 / 96 | 0 | 61.19 / 55.19 / 95.41 | 373.18 / 326.81 / 489.36 | 55.50 / 50.43 / 415.03 | excluded |
| 32 | 96 | bond | 1152 / 96 | 213 / 18 | 426 / 36 | 96 | 63.37 / 53.34 / 82.83 | 390.23 / 321.06 / 827.93 | 357.07 / 278.73 / 457.14 | excluded |
| 32 | 96 | barrier | 1152 / 96 | 0 / 0 | 0 / 0 | 0 | 51.12 / 46.06 / 70.10 | 364.14 / 291.03 / 429.35 | 51.07 / 44.36 / 82.80 | selected |
| 32 | 128 | fee | 1536 / 128 | 384 / 32 | 1536 / 128 | 0 | 65.02 / 51.36 / 76.84 | 409.85 / 343.74 / 524.85 | 84.65 / 61.85 / 104.16 | excluded |
| 32 | 128 | bond | 1536 / 128 | 384 / 32 | 768 / 64 | 128 | 63.15 / 51.93 / 85.94 | 387.60 / 324.60 / 525.89 | 469.85 / 363.93 / 566.80 | excluded |
| 32 | 128 | barrier | 1152 / 96 | 0 / 0 | 0 / 0 | 0 | 51.26 / 44.34 / 61.36 | 405.32 / 304.54 / 471.83 | 50.55 / 45.54 / 87.18 | selected |

<!-- data -->

In four conditions the two credit policies failed the consistency test.
With no disputes and 96 credits the barrier served 32 more requests per
deal. With no disputes and 128 credits only the processor clock decided.
Leaving out any one seed kept that result. The time ranges overlap.
The writer never adapts to losses, the credits are artificial and the
barrier requires a common transactional view. Reopening tests persistence
after a normal close. Neither crash recovery nor network behavior was tested.

## Replay

From the repository root run `python research/policies/analyze.py`.
It regenerates the request order from indices, independently decides
admissions, checks the reopened receipts and balances, computes the
ranking and compares every printed data row. To measure again, supply a
fresh destination path to both commands.

```sh
python research/policies/measure.py /tmp/another-deal.jsonl
python research/policies/analyze.py /tmp/another-deal.jsonl
```

A separate rerun on this host selected the barrier in all six conditions.
Its times varied. The table uses the original run alone.
