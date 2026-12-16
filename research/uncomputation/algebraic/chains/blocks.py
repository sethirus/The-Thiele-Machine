"""Fixed programs for arbitrary binary chains, in the gate order of BinaryChain.lean.

Tables are numbered 0..n-1 in forward order. The compiler never sees their values.
"""
from math import isqrt
from typing import NamedTuple


class Gate(NamedTuple):
    target: int
    op: str
    table: int | None = None


def level(n):
    if n < 0:
        raise ValueError("negative chain length")
    return (isqrt(8 * n) + 1) // 2


def counts(n):
    """Number of gates with one table or one entry per read, without unrolling."""
    word = bit = 1
    lengths = []
    for h in range(level(n), 0, -1):
        m = min(h, n)
        lengths.append(m)
        n -= m
    for m in reversed(lengths):
        # Each nonempty turn uses only slopes. In the offset, the
        # slope count satisfies S(1)=0 and S(m+1)=2 S(m)+2.
        turn = 2 ** (m + 1) - 2 if m else 2
        bias = 2 ** (m + 1) - 3 if m else 0
        cost = 2 * turn + bias
        word = 2 * word + cost
        bit = 2 * bit + cost + (2 * turn + 2**m - 2 if m else 0)
    return word, bit


def _turn(t, end, m):
    if m <= 1:
        op = "slope" if m else "always"
        i = end - 1 if m else None
        yield Gate(1-t, op, i)
        yield Gate(t, op, i)
    else:
        yield Gate(0, "slope", end-1)
        yield from _turn(t, end-1, m-1)
        yield Gate(0, "slope", end-1)
        yield from _turn(1-t, end-1, m-1)


def _offset(t, end, m):
    if m:
        if m > 1:
            for _ in range(2):
                yield from _offset(1-t, end-1, m-1)
                yield Gate(t, "slope", end-1)
        yield Gate(t, "bias", end-1)


def _chain(t, n, h):
    if not h:
        yield Gate(t, "start")
        return
    m = min(h, n)
    yield from _turn(1-t, n, m)
    yield from _chain(1-t, n-m, h-1)
    yield from _turn(t, n, m)
    yield from _chain(1-t, n-m, h-1)
    yield from _offset(t, n, m)


def program(n, target=0, *, bit=False):
    """Generate one instruction at a time. Generator stack is compiler space."""
    if target not in (0, 1):
        raise ValueError("expected a two-bit register file")
    for gate in _chain(target, n, level(n)):
        if bit and gate.op == "slope":
            yield Gate(gate.target, "zero", gate.table)
            yield Gate(gate.target, "one", gate.table)
        else:
            yield gate


def run(gates, tables, x, state):
    """Apply scalar or batched XOR gates. The original register pair is untouched."""
    pair = list(state)
    for t, op, i in gates:
        if op == "start":
            change = x
        elif op == "bias":
            change = tables[i][0]
        else:
            other = pair[1-t]
            if op == "always":
                change = other
            elif op == "slope":
                change = other & (tables[i][0] ^ tables[i][1])
            elif op in ("zero", "one"):
                change = other & tables[i][int(op == "one")]
            else:
                raise ValueError(op)
        pair[t] = pair[t] ^ change
    return tuple(pair)
