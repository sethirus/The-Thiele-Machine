"""Cross-check the coordinate reduction on coherent outputs and a returned driver."""
from decimal import Decimal as D, localcontext
from itertools import product

import numpy as np


def check_numbers():
    with localcontext() as ctx:
        ctx.prec = 60
        ln2 = D(2).ln()
        bit = D("1.380649e-23") * 300 * ln2
        thin = 2 * ln2 / 1001
        if not (D("2.865e-21") < bit < D("2.875e-21") and
                D("1.001").ln() < thin and D("721.5") < 1 / thin < D("722.5")
                and ln2 / thin == D("500.5")):
            raise ValueError("Printed heat scales changed")


def diagonalize(memory, energy, beta, driver, gates):
    """Apply an equal mixture of unitary gates, each block diagonal in the driver."""
    weights = np.exp(-beta * energy)
    bath = weights / weights.sum()
    before = np.kron(memory, np.kron(np.diag(bath), np.diag(driver)))
    after = sum(u @ before @ u.conj().T for u in gates) / len(gates)
    reduced = np.trace(after.reshape(2, 4, 2, 4), axis1=1, axis2=3)
    out_bath = np.diag(after).real.reshape(2, 2, 2).sum(axis=(0, 2))
    p, start = np.linalg.eigh(memory)
    q, finish = np.linalg.eigh(reduced)
    start, finish = (np.kron(basis, np.eye(4)) for basis in (start, finish))
    table = sum(abs(finish.conj().T @ u @ start).T ** 2 for u in gates) / len(gates)
    check = np.testing.assert_allclose
    check(table.sum(0), 1, atol=1e-12)
    check(table.sum(1), 1, atol=1e-12)
    check(table[::2, 1::2], 0, atol=1e-12)
    check(table[1::2, ::2], 0, atol=1e-12)
    joint = (np.kron(p, np.kron(bath, driver)) @ table).reshape(2, 2, 2)
    check(joint.sum(axis=(1, 2)), q, atol=1e-12)
    check(joint.sum(axis=(0, 2)), out_bath, atol=1e-12)
    check(joint.sum(axis=(0, 1)), driver, atol=1e-12)
    heat = energy @ (out_bath - bath)
    loss = q @ np.log(q) - p @ np.log(p)
    if beta * heat < loss - 1e-12:
        raise ValueError("Thermal inequality failed")
    return heat, loss


def check_cases():
    rng = np.random.default_rng(731)
    memory = np.array([[0.47, 0.21j], [-0.21j, 0.53]])
    for sign, count in product((1, -1), (1, 3)):
        gates = []
        for _ in range(count):
            u = np.zeros((8, 8), dtype=complex)
            for slot in (0, 1):
                a, b = rng.normal(size=(2, 4, 4))
                u[slot::2, slot::2] = np.linalg.qr(a + 1j * b)[0]
            gates.append(u)
        diagonalize(memory, np.array([0., 1.7]), sign, [0.2, 0.8], gates)
    swap = np.eye(8).reshape(2, 2, 2, 8).swapaxes(0, 1).reshape(8, 8)
    gap = np.log(3)
    heat, loss = diagonalize(np.eye(2)/2, np.array([0., gap]), -1, [0.5, 0.5], [swap])
    np.testing.assert_allclose(heat, -gap/4)
    if loss <= 0:
        raise ValueError("The inverted swap must remove uncertainty")


if __name__ == "__main__":
    check_numbers()
    check_cases()
    print("Heat coordinates and scales checked")
