# The Sources list, checked entry by entry

Every entry in the book's Sources list has one record in `records.json`. The record is matched to
its entry by the SHA-256 of the entry's text, so any edit to an entry makes the check fail until
the record is redone.

A record says how the work was read:

- `read`: a free copy was read. The record gives its address, the version read, the date and the
  SHA-256 of the file.
- `review`: one of the repository's own source reviews (under `research/papers/reviews/`, or
  `research/papers/heat-sources.md`) already read it.
- `unread`: no free copy could be found or opened. The record lists what was tried.

Each record also lists the claims the book makes about the work: in the entry itself, and in
every sentence of the book that cites it. A sentence is named by its unit and the 12-character key
`scripts/coverage.py` gives it. Each claim ends with one of two verdicts:

- `supported`: a passage of the copy that was read says it. The record gives the page and the
  passage.
- `attribution-only`: a plain statement of who did what, and when. The record names what
  confirms it: an abstract, a catalogue record or a free secondary source.

An unread work can carry only attribution-only claims. Where the book had said more about an
unread work than an abstract or a secondary source confirms (a page number, a theorem number, a
quotation, a detail of method), the book was cut back to what could be checked. Where a read copy
said something different from the book, the book was corrected to the copy. The credit stays in
every case: a work the book relies on is still named, even when its full text is behind a
paywall.

`mentions.json` covers the sentences that name a cited author without making a claim about that
author's listed work: the same surname on another person, a word that happens to be a surname
(six, list, good), a term such as "Turing machine" used in the book's own argument, or a sentence
that belongs to another entry's record. Each mention gives its reason.

`python3 research/papers/sources/verify.py` exits with status 0 only when every entry has its
record, every named sentence is still in the book, every claim is settled, and every sentence that
names an entry's first author (outside the Sources list) is held by a record of that author or
listed in `mentions.json`. Editing such a sentence changes its key, so it has to be checked again. Adding `--online`
fetches each read copy again and compares its SHA-256 with the record. Some publishers refuse
automated requests, so an online failure on one of those means only that the page could not be
fetched.

## How the check was made, December 2026

All 641 entries were read in seventeen batches. Each batch checked every entry against a free
copy where one could be found, and checked every citing sentence the coverage records map to
`SOURCES`. Every disagreement was then fixed in the book or settled by a recorded decision.

Two further passes followed. A placement audit reread every claim whose sentence did not name the
work's authors and moved 223 claims to the sentence that makes them and 12 to the entry itself, and dropped 7 that no
sentence makes. A name pass then searched the whole book for each entry's first-author surname and
decided all 1,058 pairs of a surname and a sentence that no record yet held: 735 claims about a
listed work, checked against its copy like the rest, and 323 that make no claim about any listed
work. The 401 pairs not held by a record of that surname are the mentions above. The pass made
eleven more corrections to the book. A twelfth, to the Euclid sentence of ledger row P27, was undone:
that row has its own review, whose record already says the question there is the book's and not Euclid's.
The pass also found one source missing: row 3a's match of the models on inputs with no answer rested
on the Coq library of undecidable problems, which now has its own entry and record.

Pages behind a login, a bot check or a refusal were not retried or fetched
another way. Shadow libraries and web archives were not used.

The copies themselves are not kept in the repository, since many are under copyright. Their
addresses and SHA-256 values are in the records.
