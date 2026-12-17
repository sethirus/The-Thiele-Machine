# Two lookups, four decisions

The claim in 56b is about the mechanisms a shortcut can use. Chapter 16
now follows the same value through two actual lookups. Replay with
`python research/frame/record_sources/cache.py --online` under CPython
3.12. The [line record](cache.json) binds the passages, release revisions
and file hashes. The online check re-reads the full six files. The
offline check uses those pinned records. No version counter is forced
or modified in the interpreter.

| Chapter 16 case | Evidence and limit |
|---|---|
| Reuse | In CPython 3.10.0, Objects/dictobject.c 247–249 and 1139–1144 supply the unsigned 64-bit increment and the stamp on replacement. PEP 509, now superseded, 289–297 describes a hypothetical stale hit. The sufficient condition for a matching counter is a multiple of the period between stamps. For a stale result the dependency must have changed too. The total counts global increments, including those elsewhere. No failure of a deployed guard was observed. |
| Refuse | In 3.12.0, Objects/typeobject.c 891–924 checks an already valid version first. For a ready mutable heap type needing a new tag, a zero next counter returns failure before the increment. The caller computes the lookup at 4741 and inserts only upon success at 4758–4766. The immutable branch has a separate limit. This refusal concerns new assignments in that interpreter, with no global loss of all existing hits. |
| Invalidate | In 3.10.0, typeobject.c 420–426 handles tag zero by clearing the cache and failing this assignment. Lines 231–244 also invalidate versions starting from the base type. In 3.12.0, 4930–4937 notify the type on a successful ordinary attribute write. Lines 771–815 recurse through subclasses and clear the flag and tag. A cache hit requires version and name at 4728–4733. Invalidating a version need not physically delete every cache entry. |
| Use a value key | In 3.12.0, Modules/_functoolsmodule.c 1184–1185 select the unbounded wrapper. Lines 896–921 build a key, look it up, call on a miss and store the result. The example uses one integer argument and a pure function. An unkeyed hidden input would invalidate the inference. |

The release comparison reads the two exhaustion branches. The arithmetic
check exercises boundary values at reduced and full widths for ready types
with already valid bases. It does not run the interpreter to overflow.

## The four writes

In the observed CPython 3.12.14 run, bit 19 of the public class flags
(Include/object.h 532 in 3.12.0) was clear for both parent and child
immediately after each write, and set for both after reading through
the child. The same integer was passed to the second lookup.

| Parent write | Child read | Even | Actual calls of the function so far |
|---|---|---|---|
| 4 | 4 | true | 1 |
| 5 | 5 | false | 2 |
| 4 | 4 | true | 2 |
| 4 | 4 | true | 2 |

The flag witnesses version validity. It does not measure a cache hit.
The second lookup records both the function call list and the wrapper's
hit and miss totals. This distinction matters even on the last write.
The book's guard experiments have their own hypotheses and checks in
L-55 through L-57. Neither of the two Python lookups is assumed to
be the permanent, finite, blind guard of that bound.

Source review of the surrounding history, including the wording of
the IBM manual, the first uses of ABA, Michie's terminology and the
monocopy sources, belongs to SOURCES. The release comparison makes no
assertion about who first invented a mechanism.
