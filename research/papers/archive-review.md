# Checking the arXiv identifiers in Sources

On December 17, 2026, the book contained 99 arXiv identifiers in
Sources. All 99 were located in archived metadata, including the
seven September and October preprints in the [source review](source-check.md).
These are snapshots of arXiv records. A snapshot can preserve a different
version from the one quoted in the book. It cannot authenticate the
wording or page numbers of the final paper.

The [annual archive](https://github.com/staeiou/arxiv_archive/tree/f043eb1d71da6ed2fb9eac63ab8707359ff606ea/processed_data/20200101/per_year)
supplies the 20 entries before 2011. The [monthly files](https://github.com/guanqun-yang/ArxivDB/tree/c980950f9ecebf80cb972b8deb5954ed14b2e725/data)
supply the other 79. To reproduce, use a temporary cache with about
1 GB free and the GitHub CLI. Keep the cache outside the repository.

```sh
dir=$(mktemp -d)
python -m scripts.check_source_archives --cache "$dir" --fetch
python -m scripts.check_source_archives --cache "$dir"
```

The second command works offline. It checks the [saved records](archive-records.json)
against the extracted titles, author fields, abstract digests and
book entries. Five additional records cover the matrix and reserve comparisons.
For decimal identifiers before 2011 restore four digits on both sides
of the point. For example, the older archive drops the initial zero
of 0809.4098 and the final zero of 1004.5330. Leave category identifiers
such as math/0606047 alone. A changed or missing record needs review.

## Differences worth checking

Ninety normalized titles occur in the corresponding entry. These are
the other nine. Read the titles in the saved records alongside the
published references before changing a citation.

| arXiv | What differs |
|---|---|
| 2205.11310 | Violaris and Marletto give the same homogenizer question after a different opening about Szilard's engine. The book gives the journal title. |
| 1805.08502 | The archive hyphenates “non-equilibrium”. |
| 1312.0331 | The archive adds a leading “The”. |
| 1302.4417 | The archive uses “applied on” where the journal citation uses “applied to”. |
| 1708.03030 | Boyd, Mandal and Crutchfield put “Above and Beyond the Landauer Bound” first. The journal citation begins with “Thermodynamics of Modularity”. |
| quant-ph/0702094 | The archive spells “Generalising” with an s. |
| 2506.05507 | The archive uses the shorter XENONnT title. See below. |
| 1707.07561 | The entry is for Bell. The link is to the named secondary source, Jaeger. |
| 1803.05316 | The two parts of the title of Fong and Spivak's book occur in reverse order. |

One further author check needs context. In the entry for Pin, the link
1611.06840 belongs to the separately named paper by Lavado and colleagues.
Their abstract concerns minimal and reduced reversible recognizers.
It does not establish what a fixed implementation must keep from
every permitted state through a specified deadline.

## What the abstracts support

* **108a and 108b.** The 2506.05507 record describes 1–140 keV data,
  electron–proton cancellation, Markovian models and exclusion of the
  original continuous spontaneous localization settings. It lists 177
  author entries in total. The book names Aprile and 177 coauthors.
  Check the journal byline before changing that count.
  [Ferrari's listing](https://github.com/cecilia-ferrari/cecilia-ferrari.github.io/blob/824bd735aa7b6e4de2932b7e4a62b0574cb21876/content/publications/xenonnt-quantum-collapse/index.md)
  and [the second bibliography](https://github.com/dachengx/dachengx.github.io/blob/6e4f83d9f5a6deee044a2f1d4552ab20974842d1/_bibliography/papers.bib)
  agree on the longer title, volume 136, article 120201 and DOI.
  The exclusion has different wording in the archived abstract. It
  lacks the quotation about colored or dissipative extensions. The
  2203.04231 abstract describes tests including X-rays and heating.
  The exact quotes, averaged equations and experimental scope still
  require the corresponding texts.
* **T24 and hard.** The abstract of 2305.19104 gives PSPACE-completeness
  for reversible pebbling and attributes the ordinary result to Gilbert,
  Lengauer and Tarjan. It says bounded fan-in. Check the precise fan-in,
  sink and finish requirements in the reductions.
* **tree-poly-reading.** The 1604.05510 abstract gives polynomial time
  for complete trees with a factor of one plus any fixed positive epsilon
  in space. This does not settle exact minimum space. The year and
  wording of the numbered question need the published version.
* **DESK-GROWTH.** See [the comparison of the operators](../frame/growth/row_play.md#positive-starts-and-rounding).

The review of the full texts and the check of historical priority remain open.


## Screening the reserve references

The archive identifies 0801.3306 as the Holroyd, Levine, Mészáros,
Peres, Propp and Wilson survey of chip-firing and rotor-routing on
directed graphs. Its abstract describes the survey and open questions.
It does not give the needed period-vector estimate. Skomra's 2109.04976
asks about the common denominator of a stationary distribution.
[Two explicit machines](../frame/growth/stationary.md#can-the-same-probability-denominator-hide-two-different-bills)
show the limit of inferring the whole reserve from that statistic.
The original theorem statements, hypotheses and extremal examples
still need direct inspection.
