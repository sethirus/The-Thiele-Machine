"""The sealed box and the refilled box as machines in Lean: the replay, an
independent numerical model of one safe bit and a small box, and weakened
sources that must fail."""
import shutil

import numpy as np
import pytest

from research.frame import check_alarm_machine as base
from research.frame import check_box_machines as check

SEALED = (check.HERE / "SealedMachine.lean").read_text()
REFILL = (check.HERE / "RefillMachine.lean").read_text()
needs_lean = pytest.mark.skipif(shutil.which("lake") is None, reason="needs the Lean toolchain")
pytestmark = pytest.mark.per_test_timeout(7200)

# One safe bit and a box of two bits. The safe is the first factor.
BOX = 2
DIM = 2 ** (1 + BOX)
RNG = np.random.default_rng(20261218)


def kron(*parts):
    out = np.array([[1.0 + 0j]])
    for part in parts:
        out = np.kron(out, part)
    return out


I2 = np.eye(2, dtype=complex)
Z = np.diag([1.0 + 0j, -1.0])


def start():
    """The safe bit paired with the first box bit; the second box bit at zero."""
    psi = np.zeros(DIM, dtype=complex)
    psi[0b000] = psi[0b110] = 2 ** -0.5
    return np.outer(psi, psi.conj())


def wear(p, rho):
    """Independent phase noise with chance p on each bit of the box."""
    for site in range(BOX):
        parts = [I2] * (1 + BOX)
        parts[1 + site] = Z
        flip = kron(*parts)
        rho = (1 - p) * rho + p * flip @ rho @ flip
    return rho


def unitary():
    raw = RNG.normal(size=(2 ** BOX, 2 ** BOX)) + 1j * RNG.normal(size=(2 ** BOX, 2 ** BOX))
    q, r = np.linalg.qr(raw)
    return q * (np.diag(r) / abs(np.diag(r)))


def turn(u, rho):
    full = np.kron(I2, u)
    return full @ rho @ full.conj().T


def deliver(rho):
    """Throw the box away and put a fresh one at zero in its place."""
    safe = rho.reshape(2, 2 ** BOX, 2, 2 ** BOX).trace(axis1=1, axis2=3)
    fresh = np.zeros((2 ** BOX, 2 ** BOX), dtype=complex)
    fresh[0, 0] = 1
    return np.kron(safe, fresh)


def entropy(rho):
    values = np.linalg.eigvalsh(rho)
    values = values[values > 1e-14]
    return float(-(values * np.log(values)).sum())


def left(rho):
    """The weight of the negative part of the table transposed on the safe."""
    table = rho.reshape(2, 2 ** BOX, 2, 2 ** BOX).transpose(2, 1, 0, 3).reshape(DIM, DIM)
    values = np.linalg.eigvalsh(table)
    return float(-values[values < 0].sum())


P = 0.1


def test_the_start_holds_the_whole_pair():
    assert abs(entropy(start())) < 1e-9
    assert abs(left(start()) - 0.5) < 1e-9


def test_a_tick_raises_the_entropy_of_the_start():
    assert entropy(wear(P, start())) > entropy(start()) + 0.1


def test_no_tick_or_unital_control_lowers_the_entropy():
    rho = start()
    for _ in range(40):
        before = entropy(rho)
        rho = turn(unitary(), wear(P, rho))
        assert entropy(rho) >= before - 1e-9


def test_a_control_that_can_be_undone_keeps_both_readings():
    rho = wear(P, start())
    for _ in range(20):
        u = unitary()
        moved = turn(u, rho)
        assert abs(entropy(moved) - entropy(rho)) < 1e-9
        assert abs(left(moved) - left(rho)) < 1e-9
        assert np.allclose(turn(u.conj().T, moved), rho)


def test_a_delivery_can_lower_the_entropy_so_it_is_no_reading_there():
    rho = start()
    for _ in range(30):
        rho = turn(unitary(), wear(0.4, rho))
    assert entropy(deliver(rho)) < entropy(rho) - 0.1


def test_nothing_done_to_the_box_restores_the_pair():
    rho = start()
    for step in range(60):
        before = left(rho)
        choice = step % 3
        rho = wear(P, rho) if choice == 0 else turn(unitary(), rho) if choice == 1 else rho
        assert left(rho) <= before + 1e-9
    assert left(deliver(rho)) <= left(rho) + 1e-9
    assert abs(left(deliver(start()))) < 1e-9


def test_the_noise_takes_some_of_the_pair():
    assert left(wear(P, start())) < left(start()) - 0.05


def test_the_balance_of_entropy_over_a_run():
    rho, added, removed = start(), 0.0, 0.0
    first = entropy(rho)
    for step in range(12):
        after = wear(P, rho)
        added += entropy(after) - entropy(rho)
        rho = after
        if step % 4 == 3:
            fresh = deliver(rho)
            removed += entropy(rho) - entropy(fresh)
            rho = fresh
    assert abs((added - removed) - (entropy(rho) - first)) < 1e-9


def test_a_delivery_removes_no_more_than_the_room():
    rho = start()
    for _ in range(30):
        rho = turn(unitary(), wear(0.4, rho))
    assert entropy(rho) - entropy(deliver(rho)) <= (BOX + 1) * np.log(2) + 1e-9


def test_the_sources_state_their_laws_on_the_machine():
    for module in (check.SEALED, check.REFILL):
        base.stated(module, check.STATED[module])


@pytest.fixture(scope="module")
def built(tmp_path_factory):
    tmp = tmp_path_factory.mktemp("box-machines")
    check.prepare(tmp)
    return tmp


@needs_lean
def test_replay(built):
    base.report(built, check.REFILL, check.REPORTS[check.REFILL])
    assert (built / "SealedMachine.olean").exists()


SEALED_MUTATIONS = {
    "a free tick": ("  | .tick _ _ => 1", "  | .tick _ _ => 0"),
    "a reading that falls": ("  read := fun x => Sᵥₙ x", "  read := fun x => - Sᵥₙ x"),
    "a free control that is not undone": (
        "    (ub : back.map 1 = 1) (undo : back ∘ₘ c = CPTPMap.id) (x : MState (Safe × Wire n)) :\n"
        "    Sᵥₙ (((CPTPMap.id (dIn := Safe)).prod c) x) = Sᵥₙ x := by",
        "    (ub : back.map 1 = 1) (undo : True) (x : MState (Safe × Wire n)) :\n"
        "    Sᵥₙ (((CPTPMap.id (dIn := Safe)).prod c) x) = Sᵥₙ x := by"),
    "membership without noise": (
        "theorem member {p : Prob} (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2) (pos : 0 < n) :\n"
        "    (sealed n p).Member Starts := by",
        "theorem member {p : Prob} (hp : True) (half : (p:ℝ) < 1/2) (pos : 0 < n) :\n"
        "    (sealed n p).Member Starts := by"),
    "a tick left out of the price": (
        "      (sealed n p).total (ticks Φ unital t) = t\n",
        "      (sealed n p).total (ticks Φ unital t) + 1 = t\n"),
    "the linear ceiling at any score": (
        "    1/2 < F →\n      (1 - a) * ((sealed n p).total tr : ℝ)",
        "    True →\n      (1 - a) * ((sealed n p).total tr : ℝ)"),
    "a smaller linear ceiling": (
        "(1 - binEntropy F / log 2) ≤ a * (n + 1) := by\n  intro a F good\n  obtain ⟨G, Φ, -, uΦ, e⟩ := shape p tr x",
        "(1 - binEntropy F / log 2) ≤ a * n := by\n  intro a F good\n  obtain ⟨G, Φ, -, uΦ, e⟩ := shape p tr x"),
    "the ceiling without the test": (
        "        Starts x → 1/2 + δ ≤ found Λ ((sealed n p).run tr x) →\n"
        "        ((sealed n p).total tr : ℝ) ≤ C * n / log n := by\n"
        "  obtain ⟨c, C, -, Cp, N, h⟩",
        "        Starts x → True →\n"
        "        ((sealed n p).total tr : ℝ) ≤ C * n / log n := by\n"
        "  obtain ⟨c, C, -, Cp, N, h⟩"),
    "the ceiling from any state": (
        "        Starts x → 1/2 + δ ≤ found Λ ((sealed n p).run tr x) →\n"
        "        ((sealed n p).total tr : ℝ) ≤ C * n / log n := by\n"
        "  obtain ⟨c, C, -, Cp, N, h⟩",
        "        True → 1/2 + δ ≤ found Λ ((sealed n p).run tr x) →\n"
        "        ((sealed n p).total tr : ℝ) ≤ C * n / log n := by\n"
        "  obtain ⟨c, C, -, Cp, N, h⟩"),
}
REFILL_MUTATIONS = {
    "free noise": ("  | .wear => 1", "  | .wear => 0"),
    "a free delivery": ("  | .deliver _ => 1", "  | .deliver _ => 0"),
    "entropy as the reading": ("  read := gone", "  read := fun x => Sᵥₙ x"),
    "a price that misses the deliveries": (
        "    (refilled n p).total tr = ticks tr + deliveries tr := by\n  induction tr with",
        "    (refilled n p).total tr = ticks tr := by\n  induction tr with"),
    "a balance that forgets the start": (
        "    added p tr x - removed p tr x = Sᵥₙ ((refilled n p).run tr x) - Sᵥₙ x := by",
        "    added p tr x - removed p tr x = Sᵥₙ ((refilled n p).run tr x) := by"),
    "a delivery that removes less": (
        "    removed p tr x ≤ deliveries tr * (((n:ℝ)+1) * log 2) := by",
        "    removed p tr x ≤ deliveries tr * log 2 := by"),
    "the rate without the test": (
        "    (endtest : 1/2 + δ ≤ found Λ ((refilled n p).run tr x)) :\n"
        "    (ticks tr : ℝ) * log (2 * A δ (Uniform.K p) * ticks tr) ≤\n"
        "      B δ (Uniform.K p) / (1 - (1 - 2*(p:ℝ))^2) * added p tr x := by",
        "    (endtest : True) :\n"
        "    (ticks tr : ℝ) * log (2 * A δ (Uniform.K p) * ticks tr) ≤\n"
        "      B δ (Uniform.K p) / (1 - (1 - 2*(p:ℝ))^2) * added p tr x := by"),
    "the rate from any state": (
        "    (begin : Starts x) (some : 0 < ticks tr)\n"
        "    (endtest : 1/2 + δ ≤ found Λ ((refilled n p).run tr x)) :\n"
        "    (ticks tr : ℝ) * log (2 * A δ (Uniform.K p) * ticks tr) ≤\n"
        "      B δ (Uniform.K p) / (1 - (1 - 2*(p:ℝ))^2) * added p tr x := by",
        "    (begin : True) (some : 0 < ticks tr)\n"
        "    (endtest : 1/2 + δ ≤ found Λ ((refilled n p).run tr x)) :\n"
        "    (ticks tr : ℝ) * log (2 * A δ (Uniform.K p) * ticks tr) ≤\n"
        "      B δ (Uniform.K p) / (1 - (1 - 2*(p:ℝ))^2) * added p tr x := by"),
    "one delivery fewer": (
        "        ((deliveries tr + 1 : ℝ) * (((n:ℝ)+1) * log 2)) := by\n  have rate",
        "        ((deliveries tr : ℝ) * (((n:ℝ)+1) * log 2)) := by\n  have rate"),
}


def test_every_weakening_names_one_place():
    for source, mutations in ((SEALED, SEALED_MUTATIONS), (REFILL, REFILL_MUTATIONS)):
        for name, (old, new) in mutations.items():
            assert source.count(old) == 1, name
            assert old != new


@needs_lean
@pytest.mark.parametrize("name", sorted(SEALED_MUTATIONS))
def test_weakened_sealed_box_fails(built, name):
    old, new = SEALED_MUTATIONS[name]
    code, out = base.compile_one(built, check.SEALED, SEALED.replace(old, new))
    assert code != 0 and "error" in out


@needs_lean
@pytest.mark.parametrize("name", sorted(REFILL_MUTATIONS))
def test_weakened_refilled_box_fails(built, name):
    old, new = REFILL_MUTATIONS[name]
    code, out = base.compile_one(built, check.REFILL, REFILL.replace(old, new))
    assert code != 0 and "error" in out


def test_sources_declare_nothing():
    for source in (SEALED, REFILL):
        for word in base.BANNED:
            assert word not in source
