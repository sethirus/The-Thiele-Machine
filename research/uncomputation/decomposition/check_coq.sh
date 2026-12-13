#!/bin/sh
# Compile ch22_settle.v against the book's ch22_toll.v in a scratch directory
# and print its assumption report.  ch22_toll.v takes about five minutes.
set -e
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
work=$(mktemp -d)
cp "$root/monograph/checks/ch22_toll.v" "$here/ch22_settle.v" "$work/"
cd "$work"
coqc ch22_toll.v > /dev/null
coqc ch22_settle.v | tee settle.log
if grep -q "Axioms:" settle.log; then echo "assumptions found"; exit 1; fi
n=$(grep -c "Closed under the global context" settle.log)
echo "ch22_settle.v: $n theorems closed under the global context"
rm -rf "$work"
