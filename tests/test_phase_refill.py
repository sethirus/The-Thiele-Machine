"""Exercise actual joint tables in the draft of 91e, including partly saved notes."""
from itertools import product

import numpy as np
import pytest


def entropy(rho):
    d = np.linalg.eigvalsh(rho)
    assert np.min(d) >= -1e-12
    assert np.sum(d) == pytest.approx(1)
    p = d[d > 1e-14]
    return -p @ np.log(p)


def reset(rho, bit):
    # Retain both indices of the safe and all other wires.
    a = np.arange(len(rho))
    low = a[(a & bit) == 0]
    result = np.zeros_like(rho)
    result[np.ix_(low, low)] = rho[np.ix_(low, low)] + rho[np.ix_(low+bit, low+bit)]
    return result


def test_reset_can_increase_joint_entropy():
    bell = np.array([1, 0, 0, 1]) / np.sqrt(2)
    together = np.outer(bell, bell)
    for rho, change in ((together, -1), (np.eye(4) / 4, 1)):
        after = reset(rho, 1)
        assert entropy(rho) - entropy(after) == pytest.approx(change * np.log(2))
        assert np.allclose(np.trace(rho.reshape(2, 2, 2, 2), axis1=1, axis2=3),
                           np.trace(after.reshape(2, 2, 2, 2), axis1=1, axis2=3))


def unpack():
    # Use the X basis on the voting wires. A phase flip exchanges its labels.
    table = np.zeros((8, 8))
    for word in range(8):
        majority = int(word.bit_count() > 1)
        minority = word ^ (7 * majority)
        table[4*majority + minority.bit_length(), word] = 1
    assert np.array_equal(table @ table.T, np.eye(8))
    return table


@pytest.mark.parametrize("spares", range(5))
def test_keep_swap_or_reset(spares):
    p = 0.1
    idle = 2**spares
    dim = 16*idle
    safe = dim // 2
    # The reference uses the X basis too. In matching bases this remains a Bell pair.
    pair = np.zeros(dim)
    pair[[0, safe + 7*idle]] = 1/np.sqrt(2)
    rho = np.outer(pair, pair)
    decode = np.kron(np.eye(2), np.kron(unpack(), np.eye(idle)))
    labels = np.arange(dim)
    distance = np.array([i.bit_count() for i in range(idle)])
    inactive_noise = (1-2*p)**distance[(labels[:, None] ^ labels[None, :]) % idle]
    gains = removed = 0.
    resets = spent = 0
    start = entropy(rho)
    for tick in range(3):
        noisy = np.zeros_like(rho)
        for mask in range(8):
            ones = mask.bit_count()
            ix = labels ^ (mask*idle)
            noisy += p**ones * (1-p)**(3-ones) * rho[np.ix_(ix, ix)]
        noisy *= inactive_noise
        gains += entropy(noisy) - entropy(rho)
        rho = decode @ noisy @ decode.T
        if tick < 2:
            for note in (idle, 2*idle):
                if spent < spares:
                    blank = 1 << spent
                    different = ((labels & blank) != 0) ^ ((labels & note) != 0)
                    ix = labels ^ (different * (blank | note))
                    rho = rho[np.ix_(ix, ix)]
                    spent += 1
                else:
                    rho = reset(rho, note)
                    resets += 1
            rho = decode.T @ rho @ decode
        removed += entropy(noisy) - entropy(rho)
    assert (spent, resets) == (spares, 4-spares)
    assert gains - removed == pytest.approx(entropy(rho) - start)
    assert -1e-10 <= removed <= resets * np.log(2) + 1e-10
    final = np.trace(rho.reshape(4, 4*idle, 4, 4*idle), axis1=1, axis2=3)
    assert final[0, 3] > 0  # A mere classical record would lose this entry.
    bell = np.array([1, 0, 0, 1]) / np.sqrt(2)
    bad = sum(p**sum(x) * (1-p)**(3-sum(x)) for x in product((0, 1), repeat=3) if sum(x) >= 2)
    assert bell @ final @ bell == pytest.approx((1+(1-2*bad)**3)/2)


def test_answer_wire_cannot_double_as_a_spare():
    # Three voters voting twice produce one two-bit note before the decoder.
    voters, ticks, width = 3, 2, 4
    spares = width - voters
    unpaid = (ticks - 1) * (voters - 1) - spares
    assert ticks * (voters - 1) == width
    assert unpaid == 1
    # Storing both note bits in one spare would identify two good histories.
    notes = [tuple(j == i for j in range(voters)) for i in range(-1, voters)]
    assert len(set(notes)) == 4 > 2**spares
