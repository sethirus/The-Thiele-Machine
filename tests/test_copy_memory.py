"""A memory in the closed world: replay, counts that do not use Coq, and
changed sources that must not compile."""

from itertools import product

import pytest

from research.frame import check_copy_memory

pytestmark = pytest.mark.per_test_timeout(3600)


def majority(v):
    return sum(v) * 2 > len(v)


def test_correction_of_n_copies_sends_half_the_states_to_each_codeword():
    """For 1, 3, 5 and 7 copies, correction to the majority sends 2^(n-1)
    states to each of the two stored values, which is n - 1 bits."""
    for n in (1, 3, 5, 7):
        counts = {}
        for v in product((0, 1), repeat=n):
            counts[majority(v)] = counts.get(majority(v), 0) + 1
        assert set(counts.values()) == {2 ** (n - 1)}


def test_noise_on_the_whole_is_one_to_one_for_n_copies():
    for n in (1, 2, 3, 4):
        seen = {
            (tuple(a ^ x for a, x in zip(v, e)), e)
            for v in product((0, 1), repeat=n) for e in product((0, 1), repeat=n)
        }
        assert len(seen) == 4 ** n


def test_correction_repairs_fewer_than_half_flips():
    for n in (3, 5, 7):
        for b in (0, 1):
            for e in product((0, 1), repeat=n):
                fixed = majority([b ^ x for x in e]) == bool(b)
                assert fixed == (sum(e) * 2 < n)


def test_the_source_states_what_the_check_pins():
    check_copy_memory.stated(check_copy_memory.source())
    with pytest.raises(RuntimeError):
        check_copy_memory.stated(check_copy_memory.source() + "\nAxiom free : False.\n")


CHANGES = {
    "noise that loses": (
        "  | (a, b, c), (x, y, z) => (xorb a x, xorb b y, xorb c z)",
        "  | (a, b, c), (x, y, z) => (a || x, b || y, c || z)",
    ),
    "correction that sends two to one": (
        "  fan box all_copies copies_dec tt = 4 /\\ Nat.log2_up 4 = 2.",
        "  fan box all_copies copies_dec tt = 2 /\\ Nat.log2_up 2 = 1.",
    ),
    "three blank states for correction": (
        "  exists g : copies -> nat, (forall s, g s < 4) /\\",
        "  exists g : copies -> nat, (forall s, g s < 3) /\\",
    ),
    "correction that repairs two flips": (
        "  weight e <= 1 -> correct (flip (stored b) e) = stored b.",
        "  weight e <= 2 -> correct (flip (stored b) e) = stored b.",
    ),
    "a stored bit that stays": (
        "  majority (flip (stored true) (true, true, false)) = false /\\",
        "  majority (flip (stored true) (true, true, false)) = true /\\",
    ),
}


@pytest.fixture(scope="module")
def kernel(tmp_path_factory):
    tmp = tmp_path_factory.mktemp("copy-memory")
    return tmp, check_copy_memory.prepare(tmp)


def test_replay(kernel, capsys):
    tmp, coqc = kernel
    check_copy_memory.check(tmp, coqc)
    assert capsys.readouterr().out.strip() == check_copy_memory.KEY % len(check_copy_memory.RESULTS)


@pytest.mark.parametrize("name", sorted(CHANGES))
def test_a_changed_source_does_not_compile(kernel, name):
    tmp, coqc = kernel
    old, new = CHANGES[name]
    text = check_copy_memory.source()
    assert text.count(old) == 1, name
    code, report = check_copy_memory.compile_copy_memory(tmp, coqc, text.replace(old, new))
    assert code != 0, (name, report[-400:])
