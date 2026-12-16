"""Exercise the actual one-bit program, including every loan and input wire."""
from itertools import product
from pathlib import Path
import subprocess

import numpy as np
import pytest

from research.uncomputation.algebraic.chains import logspace
from research.uncomputation.algebraic.chains.bit_tour import Tour, execute, flip_cost, gate_count


def pack(rows, width):
    return [int.from_bytes(np.packbits((rows >> i) & 1, bitorder='little'), 'little')
            for i in range(width)]


def audit(tour, program):
    count = 0
    for t, *controls in program:
        assert 0 <= t < tour.room
        assert len(controls) <= 2
        for i, want in controls:
            assert i != t and 0 <= i < tour.size and want in (0, 1)
            if len(controls) == 2:
                assert i < tour.room
        count += 1
    return count


@pytest.mark.parametrize("n,k,gates", [
    (1, 2, 13625), (2, 2, 98705), (1, 3, 260121), (3, 3, 1830057),
    pytest.param(3, 5, 23799647, marks=pytest.mark.per_test_timeout(240)),
])
def test_bit_tour(n, k, gates):
    t = Tour(n, k)
    assert gate_count(t) == gates
    rng = np.random.default_rng(2026)
    starts = 1 << t.room
    if k == 2:
        inputs = np.array(list(product(range(k), repeat=1+n*k)))
        cases = np.repeat(inputs, starts, axis=0)
        work = np.tile(np.arange(starts), len(inputs))
    else:
        cases = rng.integers(k, size=(starts, 1+n*k))
        work = np.arange(starts)
    # Avoid packing a large input word into a NumPy scalar.
    wires = pack(work, t.room)
    for word in cases.T:
        wires.extend(pack(word, t.b))
    before = wires.copy()
    mask = (1 << len(work)) - 1
    K = 1 << t.b
    state = work % (1 << t.w)
    expected = cases[:, 0]
    # Compare the intermediate permutation as well. The full cycle alone
    # cannot detect every change of order.
    for j in range(n):
        table = cases[:, 1+j*k:1+(j+1)*k]
        expected = table[np.arange(len(work)), expected]
        padding = np.broadcast_to(np.arange(k, K), (len(work), K-k))
        all_rows, row = np.unique(np.hstack([table, padding]), axis=0, return_inverse=True)
        perm = logspace.merged_pi(all_rows, j+1, n, K, 1 << n.bit_length())
        state = perm[row.ravel(), state]
    execute(wires, t.walk())
    assert [x & mask for x in wires] == pack(state, t.w) + before[t.w:]
    tick = audit(t, t.walk()) + audit(t, t.readings())
    assert tick * (1 << (t.w - 1)) + audit(t, t.finish()) == gates
    wires = before.copy()
    t.run(wires)
    pos = t.w + t.b
    target = before.copy()
    target[pos:pos+t.b] = pack((work >> pos) + expected, t.b)
    assert [x & mask for x in wires] == target


def test_reading_direction_repair_matters():
    t = Tour(1, 2)
    # Choosing a zero table makes the answer 0. Omitting the final correction
    # still damages every lane which started on the backwards side.
    state = [1] + [0] * (t.size - 1)
    for _ in range(1 << (t.w - 1)):
        execute(state, t.readings())
        execute(state, t.walk())
    assert state[t.w + t.b] & 1
    execute(state, t.finish())
    assert [v & 1 for v in state] == [1] + [0] * (t.size - 1)


@pytest.mark.per_test_timeout(120)
def test_coq_tour_algebra(tmp_path):
    source = Path(__file__).resolve().parents[1] / "research/frame/ChainTour.v"
    (tmp_path / source.name).write_bytes(source.read_bytes())
    result = subprocess.run(["coqc", "-q", source.name], cwd=tmp_path, check=True,
                            text=True, stdout=subprocess.PIPE)
    assert result.stdout.splitlines() == ["Closed under the global context"] * 11
    base = tmp_path / "base"
    base.mkdir()
    flags = ["-R", "base", "Kernel"]
    kernel = source.parents[2] / "coq/kernel"
    for dep in ("nfi/UniversalCertificationCost.v", "foundation/AxCore.v"):
        local = base / Path(dep).name
        local.write_bytes((kernel / dep).read_bytes())
        subprocess.run(["coqc", "-q", *flags, local.relative_to(tmp_path)], cwd=tmp_path, check=True)
    turns = source.with_name("LocalTurns.v")
    (tmp_path / turns.name).write_bytes(turns.read_bytes())
    result = subprocess.run(["coqc", "-q", *flags, turns.name], cwd=tmp_path, check=True,
                            text=True, stdout=subprocess.PIPE)
    assert result.stdout.splitlines() == ["Closed under the global context"] * 7
    spokes = source.with_name("Spokes.v")
    (tmp_path / spokes.name).write_bytes(spokes.read_bytes())
    result = subprocess.run(["coqc", "-q", *flags, spokes.name], cwd=tmp_path, check=True,
                            text=True, stdout=subprocess.PIPE)
    assert result.stdout.splitlines() == ["Closed under the global context"] * 6
    # Reconstruct every component from source, including the address layout.
    modules = {"Wires": 1, "RegisterBits": 2, "WordPath": 2, "TourLayout": 8, "TourProgram": 2}
    for name, reports in modules.items():
        unit = source.with_name(name + ".v")
        (tmp_path / unit.name).write_bytes(unit.read_bytes())
        result = subprocess.run(["coqc", "-q", *flags, unit.name], cwd=tmp_path,
                                check=True, text=True, stdout=subprocess.PIPE)
        assert result.stdout.splitlines() == ["Closed under the global context"] * reports
    subprocess.run(["coqchk", "-silent", *flags, source.stem, turns.stem, spokes.stem, *modules],
                   cwd=tmp_path, check=True)
    compare_gate_lists(tmp_path, flags)
    # The two orders disagree. A subtree can also have no children.
    (tmp_path / "Examples.v").write_text("""
From Coq Require Import List ZArith.
Require Import ChainTour LocalTurns.
Import ListNotations OrderedVisits.
Definition zero (_ : nat) := 0.
Definition flip (i : nat) := 1-i.
Example turns : cards 2 [zero;flip] [(3,0);(3,1)] =
 [leave (2,0);enter (2,1);leave (2,1);enter (3,0);leave (3,0);
  enter (3,1);leave (3,1);enter (2,0);enter (1,0);enter (0,1);
  leave (0,1);leave (1,0);enter (1,1);enter (0,0);leave (0,0);leave (1,1)].
Proof. reflexivity. Qed.
Example one : signals (around 2 1 [flip;zero] 2) = [first;star;count_ascent].
Proof. reflexivity. Qed.
Example wrapped : signals (around 2 1 [zero;flip] 2) = [first;count_ascent;star].
Proof. reflexivity. Qed.
Example padded : length (around 2 1 [zero;flip] 2) = 16.
Proof. reflexivity. Qed.
Example reversed : readback true 3 7 (rev (around 2 1 [flip;zero] 2)) = (5,8)%Z.
Proof. reflexivity. Qed.
""")
    subprocess.run(["coqc", "-q", *flags, "Examples.v"], cwd=tmp_path, check=True)


def compare_gate_lists(directory, flags):
    """Compare every target, control polarity and address in the emitted loop and repair."""
    cases = ((1, 2), (1, 3), (2, 2))
    source = """From Coq Require Import List Bool.
Require Import Wires TourProgram.
Import ListNotations.
Set Printing Width 200.
Set Printing Depth 100000.
"""
    for n, k in cases:
        d, r = (k - 1).bit_length(), n.bit_length()
        source += f"Eval vm_compute in tick {n} {k} {d} {r}.\nEval vm_compute in finish {d} {r}.\n"
    (directory / "GateLists.v").write_text(source)
    result = subprocess.run(["coqc", "-q", *flags, "GateLists.v"], cwd=directory,
                            check=True, text=True, stdout=subprocess.PIPE)
    blocks = result.stdout.split(": list gate")
    assert len(blocks) == 2*len(cases)+1 and not blocks[-1].strip()
    for (n, k), step, repair in zip(cases, blocks[::2], blocks[1::2]):
        tour = Tour(n, k)
        for block, gates in [(step, [*tour.readings(), *tour.walk()]), (repair, list(tour.finish()))]:
            def render(gate):
                t, *literals = gate
                controls = ";".join(f"({i},{str(bool(p)).lower()})" for i, p in literals)
                return f"({t},[{controls}])"
            expected = "=[" + ";".join(map(render, gates)) + "]"
            assert "".join(block.split()) == expected, (n, k)


def test_balanced_guard_count():
    tour = Tour(4, 9)
    for q in range(66):
        assert flip_cost(q) == sum(1 for _ in tour.flip(0, [(1, 0)] * q))
        assert 3*flip_cost(q) + 4 <= 8*max(1, q)**2


@pytest.mark.parametrize("n,k", [(2, 2), (1, 3), (2, 3)])
def test_enabled_exchanges(n, k):
    """Compare the actual bit instructions to the child lists for every table.

    Exercise the turn on every departure and side, including unreachable
    padded values and spare rows. Vary both borrowed wires independently.
    """
    tour = Tour(n, k)
    width = 1 << tour.b
    darts = 1 << (tour.w - 1)
    starts = 8 * darts
    tables = np.array(list(product(range(k), repeat=n*k)))
    cases = np.repeat(tables, starts, axis=0)
    work = np.tile(np.arange(starts), len(tables))
    # The two bits above the side and dart are the arbitrary loan contents.
    state = pack(work, tour.w) + [0] * (2*tour.b) + pack(work >> tour.w, 2)
    state.extend([0] * tour.b)  # turns must not depend on the initial chain value
    for word in cases.T:
        state.extend(pack(word, tour.b))
    original = state.copy()
    forward = np.empty((len(tables), darts), dtype=int)
    for idx, table in enumerate(tables):
        turn = np.arange(darts)
        for j, f in enumerate(table.reshape(n, k)):
            padded = [*f, *range(k, width)]
            for parent in range(width):
                hub = 2*((j+1)*width + parent) + 1
                ring = [hub, *(2*(j*width + child)
                               for child, value in enumerate(padded) if value == parent)]
                turn[ring] = ring[1:] + ring[:1]
        hook = list(range(2*n*width, darts, 2))
        turn[hook] = hook[1:] + hook[:1]
        forward[idx] = turn[np.arange(darts) ^ 1]
    reverse = np.argsort(forward, axis=1)
    instance = np.arange(len(work)) // starts
    side, dart = work & 1, (work >> 1) % darts
    expected = np.where(side, reverse[instance, dart], forward[instance, dart])
    execute(state, tour.walk())
    mask = (1 << len(work)) - 1
    assert [x & mask for x in state] == pack(2*expected + side, tour.w) + original[tour.w:]


@pytest.mark.parametrize("k", [2, 3, 5, 9])
def test_signed_suffixes(k):
    tour = Tour(1, k)
    # All counter, output, side (used here as enable) and loan contents.
    rows = np.arange(1 << (2*tour.b + 3))
    modulus = 1 << tour.b
    enabled = rows & 1
    counter = (rows >> 1) % modulus
    output = (rows >> (1 + tour.b)) % modulus
    output_bits = tour.bits(tour.w + tour.b)
    before = (pack(enabled, tour.w) + pack(counter, tour.b) + pack(output, tour.b)
              + pack(rows >> (1 + 2*tour.b), 2) + [0] * (tour.size - tour.room))
    for subtract in (False, True):
        state = before.copy()
        for i, bit in enumerate(tour.bits(tour.w)):
            execute(state, tour.increment(output_bits[i:], [(0, 1), (bit, 1)], subtract))
        expected = before.copy()
        delta = enabled * counter
        expected[output_bits.start:output_bits.stop] = pack(
            (output - delta if subtract else output + delta) % modulus, tour.b)
        assert [x & ((1 << len(rows)) - 1) for x in state] == expected


@pytest.mark.parametrize("n,k", [(1, 2), (2, 2), (1, 3)])
def test_whole_table_program(n, k):
    """Check the fixed reads and all loan contents, independently of the bit compiler."""
    p = logspace.gen(n, k)
    t = Tour(n, k)
    K, L = 1 << t.b, 1 << (t.w - 1)
    assert p.widths == {"D": t.w, "C": t.b, "O": t.b}
    step = [("add", "O", ("D", "C"), "x0"), ("add", "C", ("D",), None)]
    step.extend(("perm", "D", (), ("f", j)) for j in range(1, n+1))
    assert [op[:4] for op in p.ops] == step*L + [("add", "O", ("D",), None)]
    assert len(p.ops) == L*(n+2)+1 < 8*k*(n+1)*(n+2)+1
    rows = np.array(list(product(range(k), repeat=1+n*k)))
    tables = np.tile(np.arange(K), (len(rows), n, 1))
    tables[:, :, :k] = rows[:, 1:].reshape(-1, n, k)
    start = rows[:, 0]
    items = logspace.items_of(start, tables)
    assert logspace.check_single_cycle(start, tables, n, k)
    assert logspace.check_perm_ops(p, items)
    loan = np.indices([2*L, K, K]).reshape(3, -1)
    before = {name: np.tile(values, (len(rows), 1)) for name, values in zip(p.widths, loan)}
    assert logspace.verify(p, items, before, start, tables)
