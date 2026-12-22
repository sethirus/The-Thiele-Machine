#!/bin/bash
set -euo pipefail

source_dir=$(cd "$(dirname "$0")" && pwd)
papers_dir="$source_dir/../research/papers"
for tool in pdflatex pdftotext pdfinfo; do
    command -v "$tool" >/dev/null || { echo "Missing publication tool: $tool" >&2; exit 1; }
done

# The book reads the companion volume's labels and the specification reads
# both. Build all three in the same fresh directory so an obsolete label in
# the checkout cannot resolve a reference.
stage=$(mktemp -d)
trap 'rm -rf -- "$stage"' EXIT
mkdir "$stage/book" "$stage/papers"
ln -s "$source_dir"/*.tex "$source_dir"/*.sty "$source_dir/figs" "$source_dir/artwork" "$stage/book/"
ln -s "$papers_dir"/*.tex "$stage/papers/"

build_document() {
    local stem="$1" text_output="${2:-}" pass metadata
    echo "Building ${stem}.tex"
    for pass in 1 2 3; do
        if ! pdflatex -interaction=nonstopmode -halt-on-error "${stem}.tex" >build.log 2>&1; then
            tail -50 build.log >&2
            return 1
        fi
    done
    if grep -iE 'Rerun to get (cross-references|outlines)|There were (undefined (references|citations)|multiply-defined labels)|LaTeX Warning: (Reference|Citation).*undefined|Overfull \\hbox' "${stem}.log"; then
        echo "Publication check failed in ${stem}.tex" >&2
        return 1
    fi
    metadata=$(LC_ALL=C pdfinfo "${stem}.pdf")
    if ! grep -Eq '^Pages: +[1-9][0-9]*$' <<< "$metadata" ||
       ! grep -Eq '^Title: +[^[:space:]]' <<< "$metadata" ||
       ! grep -Eq '^Author: +Devon Thiele$' <<< "$metadata"; then
        echo "Missing pages or incorrect publication metadata in ${stem}.pdf" >&2
        return 1
    fi
    if [[ -n "$text_output" ]]; then
        pdftotext -layout "${stem}.pdf" "$text_output"
        test -s "$text_output"
    fi
    grep '^Pages:' <<< "$metadata"
}

cd "$stage/book"
build_document workings workings.txt
build_document monograph monograph.txt
build_document thiele_machine_math_spec math_spec_plaintext.txt
cd "$stage/papers"
build_document sealed_dephasing
build_document room_time_erasure

# A LaTeX failure in any volume leaves the published copies intact.
cp "$stage/book/"{workings.pdf,workings.txt,monograph.pdf,monograph.txt,thiele_machine_math_spec.pdf,math_spec_plaintext.txt} "$source_dir/"
cp "$stage/papers/"{sealed_dephasing.pdf,room_time_erasure.pdf} "$papers_dir/"
echo "Built all five publications and all three text editions."
