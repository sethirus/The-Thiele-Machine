#!/bin/sh
# Compile ch22_settle.v against the book's ch22_toll.v in a scratch directory
# and print its assumption report.  ch22_toll.v takes about five minutes.
# The check fails if the file admits anything, if any printed theorem rests
# on an axiom, or if a theorem of the settle wall, the in-room law or the
# settle time (claim E) is missing from the report.
set -e
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp "$root/coq/kernel/nfi/UniversalCertificationCost.v" "$root/monograph/checks/ch22_toll.v" "$here/ch22_settle.v" "$work/"
cd "$work"
if grep -Eq "^[[:space:]]*(Admitted|Axiom|Parameter|Hypothesis|Variable|Conjecture)" ch22_settle.v; then
  echo "ch22_settle.v admits or assumes something"; exit 1
fi
for t in move_commit_merges settle_split settle_glue return_needs_a_mark settle_ceiling settle_attained settle_law \
         input_ceiling input_attained input_law \
         R0_is_the_free_reach_time Cl_is_the_clean_time a_round_trip_pays_the_recipe \
         round_trip_floor round_trip_plays settle_time_floor settle_time_floor_copy \
         settle_time_plays settle_time_plays_copy settle_within settle_within_copy \
         settle_time_law settle_time_law_copy no_mark_settle_time; do
  grep -q "^Theorem $t " ch22_settle.v || { echo "theorem $t is missing"; exit 1; }
  grep -q "^Print Assumptions $t\.$" ch22_settle.v || { echo "theorem $t is not reported"; exit 1; }
done
coqc UniversalCertificationCost.v > /dev/null
coqc ch22_toll.v > /dev/null
# POSIX pipelines return the last command's status. Preserve a late Coq failure
# even if it happens after the last Print Assumptions.
if ! coqc ch22_settle.v > settle.log 2>&1; then
  cat settle.log >&2
  exit 1
fi
cat settle.log
if grep -q "Axioms:" settle.log; then echo "assumptions found"; exit 1; fi
want=$(grep -c "^Print Assumptions" ch22_settle.v)
n=$(grep -c "Closed under the global context" settle.log)
echo "ch22_settle.v: $n of $want theorems closed under the global context"
if [ "$n" != "$want" ]; then exit 1; fi
