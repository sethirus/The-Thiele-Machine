"""Check the printed recurrences against actual code and independent raw tables."""
from itertools import product
from pathlib import Path
import subprocess

import numpy as np
import pytest

from research.uncomputation.algebraic.chains import onebit


@pytest.mark.parametrize("k,mode,limit", [(2, "aff", 65), (2, "mat", 13),
                                          (3, "mat", 9), (4, "mat", 7), (5, "mat", 5)])
def test_emitted_cost(k, mode, limit):
    for n in range(1, limit + 1):
        gen = onebit.Gen(k, n, mode, emit=False).build()
        assert gen.count == onebit.count_ops(k, n, mode)
    assert onebit.count_ops(2, 3, "aff") == 47
    assert onebit.count_ops(3, 3, "mat") == 1092


def test_odd_and_even_towers():
    for j in range(41):
        n = 2**j
        assert 3*onebit.count_ops(2, 2*n, "aff") == 64*n*n - 15*3**j - 4
        assert 3*onebit.count_ops(2, 3*n, "aff") == 184*n*n - 39*3**j - 4
        for k in range(2, 10):
            weight = sum(x.bit_count() for x in range(k))
            entries, rem = divmod((4*k)**(j+2) - 4*k, 4*k-1)
            assert rem == 0
            assert onebit.count_ops(k, 2*n, "mat") == k*weight*(2 + 2*entries)


@pytest.mark.parametrize("k,n,mode", [(2, 3, "aff"), (2, 3, "mat"), (3, 2, "mat"),
                                      (4, 1, "mat"), (5, 1, "mat")])
def test_all_tables(k, n, mode):
    prog = onebit.Gen(k, n, mode).build().P
    b = (k - 1).bit_length()
    width = max(3, b+1)
    assert prog.widths == [1]*width
    assert prog.outs == list(range(b))
    assert len(prog.ins) == onebit.count_ops(k, n, mode)
    for dst, _, reads, item in prog.ins:
        assert dst not in reads and len(reads) <= 2
        assert item in {None, "x0", *(f"f{i+1}" for i in range(n))}
    rows = np.array(list(product(range(k), repeat=1+n*k)), dtype=np.int64)
    x = rows[:, 0]
    tables = rows[:, 1:].reshape(-1, n, k)
    answer = x.copy()
    for i in range(n):
        answer = tables[np.arange(len(rows)), i, answer]
    for state in product(range(2), repeat=width):
        registers = [np.full((1, len(rows)), s, dtype=np.int64) for s in state]
        prog.run(registers, x, tables)
        for i, s in enumerate(state):
            assert np.all(registers[i] == (s ^ ((answer >> i) & 1)))


@pytest.mark.parametrize("k,n,mode", [(1, 1, "mat"), (2, 0, "aff"), (3, 2, "aff"),
                                      (2, 2, "other")])
def test_invalid(k, n, mode):
    for build in (onebit.Gen, onebit.count_ops):
        with pytest.raises(ValueError):
            build(k, n, mode)


@pytest.mark.per_test_timeout(120)
def test_two_bit_search(tmp_path):
    source = Path(onebit.__file__).with_name("symmetry.cpp")
    exe = tmp_path / "search"
    subprocess.run(["g++", "-std=c++17", "-O3", str(source), "-o", str(exe)], check=True)
    # Rows, distinct gates, ball size, shortest length or strict exclusion.
    # Each reduced AND search through three bits is followed by the full ball.
    result = subprocess.check_output([str(exe)], text=True)
    assert result.splitlines() == [
        "8 535 124236 4",
        "2 31 31 1", "2 31 31 1",
        "4 55 700 4", "4 55 1356 4",
        "8 79 121196 8", "8 79 698684 8",
        "16 103 2349892 >10",
    ]
