#!/bin/sh
# Rebuild the definition and its dependencies from source, then check both
# general statements on the actual AxSys type.
set -eu
root=$(cd "$(dirname "$0")/../.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
mkdir "$tmp/kernel"
cp "$root"/coq/kernel/nfi/UniversalCertificationCost.v \
   "$root"/coq/kernel/nfi/CommitmentVsErasure.v \
   "$root"/coq/kernel/nfi/PermanentCertification.v \
   "$root"/coq/kernel/foundation/AxCore.v \
   "$root"/coq/kernel/foundation/AxMerge.v \
   "$root"/coq/kernel/foundation/AxThiele.v "$tmp/kernel/"
cp "$root/research/frame/RepeatedClose.v" "$tmp/"
cd "$tmp"
for file in UniversalCertificationCost CommitmentVsErasure PermanentCertification AxCore AxMerge AxThiele; do
    coqc -q -R kernel Kernel "kernel/$file.v" > "$file.log"
done
coqc -q -R kernel Kernel RepeatedClose.v
coqchk -silent -R kernel Kernel RepeatedClose
