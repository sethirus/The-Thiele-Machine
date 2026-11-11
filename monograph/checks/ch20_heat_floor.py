"""Checks of where the heat floor comes from, chapter twenty of the book.

Plain chances throughout, natural logs, kT = 1/beta. A memory with two states and a bath with a
few states, each with an energy; the bath starts with the chance heat gives it at temperature 1/beta
(each state's chance proportional to e^(-beta E)); the step is a reshuffle of the joint states (it
loses nothing), or an average of reshuffles (it keeps the even spread).

Shown here by trying every case it can, and many random ones:
  - the floor: beta * (heat into the bath) >= the memory's uncertainty lost, whenever the bath
    starts thermal at a temperature above zero and apart from the memory;
  - the two lines behind it: the pair's uncertainty is the same after a reshuffle, the pair holds at
    most the two counted separately, and the bath's rise is at most beta * heat;
  - a driver that starts apart from the memory and the bath taken together and ends every run as it
    began: worked out on the whole state, the floor still holds;
  - a warm bath never settles a memory that could be either way: the memory's smaller chance after
    the step is never zero;
  - each condition does work: drop it and the floor breaks somewhere (a step that merges the
    memory's states on its own, a bath that starts away from thermal, a blank spin with one energy
    for both states, a bath spin that already matches the memory, a driver that starts as a copy of
    the bath's state, a driver apart from the memory and from the bath one at a time but not from
    the two together, a temperature below zero).
"""
import math
import random
from itertools import permutations

random.seed(20)
fails = []


def H(p):
    return -sum(x * math.log(x) for x in p if x > 0)


def gibbs(energies, beta):
    w = [math.exp(-beta * e) for e in energies]
    z = sum(w)
    return [x / z for x in w]


def joint(mem, bath):
    return [m * b for m in mem for b in bath]


def marginals(j, nb):
    mem = [sum(j[0:nb]), sum(j[nb:2 * nb])]
    bath = [j[k] + j[nb + k] for k in range(nb)]
    return mem, bath


def step(j, perm):
    out = [0.0] * len(j)
    for i, x in enumerate(j):
        out[perm[i]] += x
    return out


def heat(bath_before, bath_after, energies):
    return sum(e * (a - b) for e, a, b in zip(energies, bath_after, bath_before))


def floor_holds(mem, bath, energies, beta, perm):
    j = joint(mem, bath)
    j2 = step(j, perm)
    mem2, bath2 = marginals(j2, len(bath))
    q = heat(bath, bath2, energies)
    lost = H(mem) - H(mem2)
    return beta * q - lost, j, j2, mem2, bath2, q


# Every reshuffle, small baths, thermal start: the floor and the two lines behind it.
for nb in (1, 2, 3):
    for _ in range(60):
        energies = [random.uniform(0, 4) for _ in range(nb)]
        beta = random.uniform(0.2, 3.0)
        bath = gibbs(energies, beta)
        mem = [random.random() for _ in range(2)]
        s = sum(mem)
        mem = [m / s for m in mem]
        for perm in permutations(range(2 * nb)):
            slack, j, j2, mem2, bath2, q = floor_holds(mem, bath, energies, beta, perm)
            if slack < -1e-9:
                fails.append('floor, every reshuffle')
            if abs(H(j) - H(j2)) > 1e-9:
                fails.append('pair uncertainty kept')
            if H(j2) > H(mem2) + H(bath2) + 1e-9:
                fails.append('pair at most the two apart')
            if H(bath2) - H(bath) > beta * q + 1e-9:
                fails.append('bath rise at most beta * heat')

# Larger baths, random reshuffles, and averages of reshuffles (they keep the even spread).
for _ in range(3000):
    nb = random.randint(2, 7)
    energies = [random.uniform(0, 6) for _ in range(nb)]
    beta = random.uniform(0.2, 3.0)
    bath = gibbs(energies, beta)
    p = random.random()
    mem = [p, 1 - p]
    perms = [random.sample(range(2 * nb), 2 * nb) for _ in range(3)]
    order = sorted(range(2 * nb), key=lambda i: -joint(mem, bath)[i])
    purest = [0] * (2 * nb)
    for rank, i in enumerate(order):
        purest[i] = rank
    perms.append(purest)
    weights = [random.random() for _ in perms]
    weights = [w / sum(weights) for w in weights]
    j = joint(mem, bath)
    mixed = [0.0] * (2 * nb)
    for w, perm in zip(weights, perms):
        for i, x in enumerate(step(j, perm)):
            mixed[i] += w * x
    for j2 in (step(j, purest), mixed):
        mem2, bath2 = marginals(j2, nb)
        if beta * heat(bath, bath2, energies) - (H(mem) - H(mem2)) < -1e-9:
            fails.append('floor, larger baths and averages')

# A driver that starts apart from the memory and the bath taken together and ends every run as it
# began. The whole state is (memory, bath, driver); the step is a reshuffle of all of it that never
# changes the driver. The chances after are worked out on the whole state and only then split up, so
# nothing here assumes the pair sees an average of reshuffles; the floor is checked on the result.
for _ in range(2000):
    nb = random.randint(2, 5)
    nd = random.randint(1, 4)
    energies = [random.uniform(0, 5) for _ in range(nb)]
    beta = random.uniform(0.2, 3.0)
    bath = gibbs(energies, beta)
    p = random.random()
    mem = [p, 1 - p]
    w = [random.random() for _ in range(nd)]
    driver = [x / sum(w) for x in w]
    whole = {(m, b, d): mem[m] * bath[b] * driver[d] for m in (0, 1) for b in range(nb) for d in range(nd)}
    pair_states = [(m, b) for m in (0, 1) for b in range(nb)]
    move = {}
    for d in range(nd):
        shuffled = random.sample(pair_states, len(pair_states))
        for src, dst in zip(pair_states, shuffled):
            move[src + (d,)] = dst + (d,)
    if len(set(move.values())) != len(move):
        fails.append('driver step not one to one')
    after = {}
    for s, x in whole.items():
        after[move[s]] = after.get(move[s], 0.0) + x
    mem2 = [sum(x for (m, b, d), x in after.items() if m == v) for v in (0, 1)]
    bath2 = [sum(x for (m, b, d), x in after.items() if b == v) for v in range(nb)]
    drv2 = [sum(x for (m, b, d), x in after.items() if d == v) for v in range(nd)]
    if any(abs(a - b) > 1e-12 for a, b in zip(driver, drv2)):
        fails.append('driver chances moved')
    if beta * heat(bath, bath2, energies) - (H(mem) - H(mem2)) < -1e-9:
        fails.append('floor, driver apart and returned')

# A warm bath never settles a memory that could be either way.
for _ in range(2000):
    nb = random.randint(1, 6)
    energies = [random.uniform(0, 10) for _ in range(nb)]
    beta = random.uniform(0.1, 3.0)
    bath = gibbs(energies, beta)
    p = random.uniform(0.01, 0.99)
    j = joint([p, 1 - p], bath)
    order = sorted(range(2 * nb), key=lambda i: -j[i])
    best_error = sum(j[i] for i in order[nb:])
    if not best_error > 0:
        fails.append('warm bath settles exactly')
    # The floor on the error: the memory's smaller chance after is at least the bath's smallest
    # chance, times the bath's number of states, times the memory's smaller chance before.
    if best_error < nb * min(bath) * min(p, 1 - p) - 1e-12:
        fails.append('warm bath floor')

# Controls: drop a condition and the floor must break somewhere.
broken = {'bath starts away from thermal': False, 'bath already holds the road': False,
          'temperature below zero': False, 'a blank spin with one energy': False,
          'a step that merges on its own': False, 'a driver that copies the bath': False,
          'a driver apart from each but not from the two together': False}
# A step that merges the memory's two states on its own (the memory is set to 0, the bath is left
# alone): it loses something, so the first condition fails, and no heat goes anywhere.
energies = [0.0, 1.0, 2.5]
bath = gibbs(energies, 1.0)
mem = [0.5, 0.5]
j = joint(mem, bath)
merged = [0.0] * len(j)
for i, x in enumerate(j):
    merged[i % len(bath)] += x
mem2, bath2 = marginals(merged, len(bath))
if H(mem) - H(mem2) > 0.5 and abs(heat(bath, bath2, energies)) < 1e-12:
    broken['a step that merges on its own'] = True
# A driver that starts as an exact copy of which level the bath is in (so it holds nothing about
# the memory): the bath has two pairs of levels with one energy in each pair. If the memory reads 1,
# move the bath to the other level of its pair and set the memory to 0; the driver is left alone. On
# every state that can occur this is one to one, and the driver ends exactly as it began.
levels = [0.0, 0.0, 1.0, 1.0]
partner = {0: 1, 1: 0, 2: 3, 3: 2}
g = gibbs(levels, 1.0)
start = {}
for m in (0, 1):
    for b in range(4):
        start[(m, b, b)] = 0.5 * g[b]
after = {}
for (m, b, d), x in start.items():
    key = (0, partner[b], d) if m == 1 else (m, b, d)
    if key in after:
        fails.append('driver control not one to one')
    after[key] = x
mem_before = [sum(x for (m, b, d), x in start.items() if m == v) for v in (0, 1)]
mem_after = [sum(x for (m, b, d), x in after.items() if m == v) for v in (0, 1)]
bath_before = [sum(x for (m, b, d), x in start.items() if b == v) for v in range(4)]
bath_after = [sum(x for (m, b, d), x in after.items() if b == v) for v in range(4)]
driver_same = all(sum(x for (m, b, d), x in after.items() if d == v)
                  == sum(x for (m, b, d), x in start.items() if d == v) for v in range(4))
if (driver_same and H(mem_before) - H(mem_after) > 0.5
        and abs(heat(bath_before, bath_after, levels)) < 1e-12):
    broken['a driver that copies the bath'] = True
for _ in range(3000):
    nb = random.randint(2, 5)
    energies = [random.uniform(0, 4) for _ in range(nb)]
    beta = random.uniform(0.2, 3.0)
    w = [random.random() for _ in range(nb)]
    bath = [x / sum(w) for x in w]
    p = random.random()
    mem = [p, 1 - p]
    j = joint(mem, bath)
    order = sorted(range(2 * nb), key=lambda i: -j[i])
    purest = [0] * (2 * nb)
    for rank, i in enumerate(order):
        purest[i] = rank
    mem2, bath2 = marginals(step(j, purest), nb)
    if beta * heat(bath, bath2, energies) - (H(mem) - H(mem2)) < -1e-9:
        broken['bath starts away from thermal'] = True
# A bath spin that always matches the memory, its own chances thermal: flip the memory when it
# reads one. The memory ends settled, and the bath's chances don't move, so no heat.
gap, beta = 1.3, 1.0
g = gibbs([0.0, gap], beta)
before = {(0, 0): g[0], (1, 1): g[1]}
after = {}
for (m, b), x in before.items():
    after[(m ^ b, b)] = after.get((m ^ b, b), 0) + x
mem_before = [before.get((0, 0), 0), before.get((1, 1), 0)]
mem_after = [sum(x for (m, b), x in after.items() if m == 0), sum(x for (m, b), x in after.items() if m == 1)]
bath_before = [g[0], g[1]]
bath_after = [sum(x for (m, b), x in after.items() if b == 0), sum(x for (m, b), x in after.items() if b == 1)]
if H(mem_before) - H(mem_after) > 0.1 and abs(heat(bath_before, bath_after, [0.0, gap])) < 1e-12:
    broken['bath already holds the road'] = True
# A bath spin with more chance in its higher state (beta below zero), swapped with an even memory:
# the memory loses uncertainty while the bath gives up energy. What breaks is the floor read as heat,
# q >= kT * (uncertainty lost); in the form beta * q >= uncertainty lost it still holds, as Reeb and
# Wolf's Theorem 3 allows any beta.
beta = -2.0
g = gibbs([0.0, 1.0], beta)
q = 1.0 * (0.5 - g[1])
lost = H([0.5, 0.5]) - H(g)
if lost > 0 and q < 0 and q < lost / beta:
    broken['temperature below zero'] = True
if beta * q - lost < -1e-9:
    fails.append('below zero, the beta form of the floor should still hold')
# A blank spin whose two states have one energy, swapped with the memory: the memory ends settled
# whatever it held, the spin holds what the memory held, and no energy moves.
spin_energies = [0.7, 0.7]
mem = [0.5, 0.5]
spin = [1.0, 0.0]
j = joint(mem, spin)
swap = [0] * 4
for m in (0, 1):
    for s in (0, 1):
        swap[2 * m + s] = 2 * s + m
mem2, spin2 = marginals(step(j, swap), 2)
q = heat(spin, spin2, spin_energies)
if mem2 != [1.0, 0.0] or spin2 != [0.5, 0.5]:
    fails.append('blank spin swap')
if H(mem) - H(mem2) > 0.5 and abs(q) < 1e-12:
    broken['a blank spin with one energy'] = True
# A driver apart from the memory and from the bath one at a time, but not from the two together: the
# memory bit m is even, the bath spin b has one energy for both states, and the driver is m XOR b.
# Flipping the memory when the driver XOR the bath reads one resets it, and no energy moves.
start3 = {(m, b, m ^ b): 0.25 for m in (0, 1) for b in (0, 1)}
after3 = {}
for (m, b, d), x in start3.items():
    key = (m ^ (d ^ b), b, d)
    if key in after3:
        fails.append('xor control not one to one')
    after3[key] = x
mem_b = [sum(x for (m, b, d), x in start3.items() if m == v) for v in (0, 1)]
mem_a = [sum(x for (m, b, d), x in after3.items() if m == v) for v in (0, 1)]
apart_one_at_a_time = all(abs(sum(x for (m, b, d), x in start3.items() if m == u and d == v) - 0.25) < 1e-12
                          and abs(sum(x for (m, b, d), x in start3.items() if b == u and d == v) - 0.25) < 1e-12
                          for u in (0, 1) for v in (0, 1))
bath_same = all(abs(sum(x for (m, b, d), x in after3.items() if b == v) - 0.5) < 1e-12 for v in (0, 1))
if apart_one_at_a_time and bath_same and H(mem_b) - H(mem_a) > 0.5:
    broken['a driver apart from each but not from the two together'] = True
for name, b in broken.items():
    if not b:
        fails.append('control did not break: ' + name)

print('failures:', len(fails), sorted(set(fails))[:10])
