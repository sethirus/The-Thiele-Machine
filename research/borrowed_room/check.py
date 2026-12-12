"""Enumerate classical encodings of two fair coins and one fair borrowed bit."""

from itertools import product


def check():
    # The low bit of an input is borrowed. The other two bits are the coins.
    # For each subset of inputs arriving in one state, the optimal prediction
    # of each bit separately is a majority vote. Record its number of errors.
    errors = []
    for subset in range(256):
        inputs = [i for i in range(8) if subset & (1 << i)]
        ones = [sum((i >> bit) & 1 for i in inputs) for bit in range(3)]
        errors.append(tuple(min(n, len(inputs) - n) for n in ones))

    best = {}
    checked = 0
    for encoding in product(range(4), repeat=8):
        groups = [0] * 4
        for source, state in enumerate(encoding):
            groups[state] |= 1 << source
        borrowed, first, second = map(sum, zip(*(errors[g] for g in groups)))
        correct = 16 - first - second
        collapsed = sum(encoding[i] == encoding[i + 1] for i in range(0, 8, 2))
        assert correct <= 12 + borrowed
        assert correct <= 12 + collapsed
        assert borrowed >= collapsed
        best[borrowed] = max(correct, best.get(borrowed, 0))
        checked += 1
    assert best == {e: 12 + e for e in range(5)}
    print(f"{checked} encoders checked")
    for e, correct in sorted(best.items()):
        print(f"{e}/8 return errors: {correct}/16 correct coin answers")


if __name__ == "__main__":
    check()
