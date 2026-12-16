"""Exact rational checks for the finite vote construction and the cited revision."""
from base64 import b64decode
from fractions import Fraction
from hashlib import sha256
from math import comb
from pathlib import Path
import argparse
import json
import subprocess

PROJECT = "eybmits/fresh-qubits-memory"
REVISION = "13d9a4507259b29a0e23c5a598910e5831e6f4f0"
FILE = "paper/memory_limits_prl_2026-12-12-v2.pdf"
SHA256 = "60f15777ff284948355330def21bb0bf511059a581dfcaec75c107505cf116d4"


def source(data):
    if sha256(data).hexdigest() != SHA256:
        raise ValueError("Different December manuscript")
    text = subprocess.check_output(["pdftotext", "-raw", "-", "-"], input=data).decode()
    pages = [" ".join(p.split()) for p in text.split("\f")]
    for number, phrase in [
        (1, "Fresh Qubits, Not Size, Set the Memory of Noisy Quantum Systems"),
        (2, "agree on their last L inputs"),
        (2, "For every k ≥ 4, a collective memory"),
        (2, "W(ε) ≥ (1 − ε) eκkΛ(q2 ) − 1"),
        (2, "κk = k ln 2 − O(log k)"),
        (5, "the optimal rate at weak noise"),
        (18, "Compression merges"),
        (20, "Proof of Theorem 1(iii)"),
    ]:
        if phrase not in pages[number-1]:
            raise ValueError(f"Check text extraction on page {number}: {phrase}")


def enclosure(a, m):
    """Each tail denominator is at least the first omitted denominator."""
    if not 0 < a < 1 or m < 1:
        raise ValueError("need 0 < q² < 1 and at least one delivery age")
    # Round individual terms outwards to keep a common small denominator.
    d = 10**18
    partial = Fraction(sum(int(d*a**i / (1-a**i)) for i in range(1, m+1)), d)
    tail = a**(m+1) / (1-a)
    return partial + tail, partial + Fraction(m, d) + tail / (1-a**(m+1))


def write(word, n, k, letter):
    """Complementary lists. Enumerate only tiny registers, including ties."""
    if n % 2 != 1 or k < 4 or not 0 <= word < 2**n or letter not in (0, 1, None):
        raise ValueError("invalid vote or supply")
    old = int(word.bit_count() > n//2)
    new = old if letter is None else letter
    mask = 2**n-1
    zero = sorted((v for v in range(2**n) if v.bit_count() <= n//2),
                  key=lambda v: (v.bit_count(), v))
    rank = zero.index(word ^ (mask if old else 0))
    row, remainder = divmod(rank, 2**(k-3))
    return zero[row] ^ (mask if new else 0), letter, old ^ new, remainder


def wash(n, minority, q):
    """Distribution of the number voting against the earlier majority."""
    p = (1-q)/2
    def mass(size, j, prob):
        return comb(size, j) * prob**j * (1-prob)**(size-j)
    out = [0]*(n+1)
    for i in range(minority+1):
        for j in range(n-minority+1):
            out[i+j] += mass(minority, i, 1-p)*mass(n-minority, j, p)
    return out


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    mode = args.add_mutually_exclusive_group()
    mode.add_argument("--pdf", type=Path)
    mode.add_argument("--online", action="store_true")
    opts = args.parse_args()
    if opts.online or opts.pdf:
        if opts.online:
            raw = subprocess.check_output(
                ["gh", "api", f"repos/{PROJECT}/contents/{FILE}?ref={REVISION}"])
            data = b64decode(json.loads(raw)["content"])
        else:
            data = opts.pdf.read_bytes()
        source(data)
        print("Matched the pinned December draft and located the comparison passages.")
    for q in (Fraction(1, 2), Fraction(9, 10), Fraction(99, 100)):
        lo, hi = enclosure(q*q, 1024)
        scale = 10**9
        print(f"q={q}: {int(lo*scale)}/{scale} < rate < {int(hi*scale)+1}/{scale}")
