"""Check the five-letter reduction and replay its three exclusions on eight states."""
from itertools import combinations_with_replacement
from pathlib import Path
import subprocess
import tempfile

# Counts after fixing the first triple up to simultaneous conjugation.
EXCLUSIONS = {
    "012031203123": (21202380, 2901164536),
    "012031203213": (21202380, 3768796296),
    "012301230123": (12588108, 2353273512),
}


def canonical(word):
    def rename(w):
        labels = {}
        return "".join(labels.setdefault(c, str(len(labels))) for c in w)

    return min(rename(s[i:] + s[:i]) for s in (word, word[::-1])
               for i in range(len(s)))


def possible(word):
    """Necessary conditions only. The three arcs start after each read of x."""
    for x in set(word):
        i = word.index(x)
        arcs = (word[i+1:] + word[:i]).split(x)
        other = set(word) - {x}
        for k, u in enumerate(arcs):
            a, b = arcs[(k+1) % 3], arcs[(k+2) % 3]
            for y in other - set(u):
                if set(a) != other or set(b) != other:
                    return False
                if a.count(y) == 1 and set(a.split(y)[1]) != other - {y}:
                    return False
                if b.count(y) == 1 and set(b.split(y)[0]) != other - {y}:
                    return False
    return True


def extend(words, letter):
    result = set()
    for w in words:
        for i, j, k in combinations_with_replacement(range(len(w)), 3):
            v = w[:i] + letter + w[i:j] + letter + w[j:k] + letter + w[k:]
            if possible(v):
                result.add(canonical(v))
    return result


def cover(exclusions=EXCLUSIONS):
    words = {"000"}
    for x, expected in zip("1234", (2, 4, 8, 12)):
        words = extend(words, x)
        if len(words) != expected:
            raise ValueError("Unexpected number of circular orders")
    return {w for w in words if not any(
        canonical(w.replace(x, "")) in exclusions for x in set(w))}


def check_result(text):
    header = "40320 permutations, 763 nonidentity involutions, 40110 triples, 33 orbits"
    if text.splitlines() != [header, *(f"{w} {n} {m}" for w, (n, m) in EXCLUSIONS.items())]:
        raise ValueError("Incomplete four-letter enumeration")


if __name__ == "__main__":
    if cover():
        raise ValueError("Missing four-letter pattern")
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "three_reads"
        subprocess.run(["g++", "-std=c++17", "-O3", "-march=native", "-Wall", "-Wextra",
                        "-Werror", Path(__file__).with_name("ThreeReads.cpp"), "-o", exe],
                       check=True)
        check_result(subprocess.check_output([exe], text=True))
    print("All twelve orders excluded")
