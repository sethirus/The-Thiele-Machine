"""Chapter two: what a step that is the same every time pays on Ouldridge and
Wolpert's own example, by their formula.

Their model: a machine reads one letter per step; the local state is the pair
(letter, state before); the step sends it to (letter, state after).  The pairs
that land on one output form an island.  The physical step is the same at
every letter, so it carries one fixed guess q at where in each island it is.
With the letters drawn independently, the entropy step i cannot get back is
the cross entropy, over islands, of where the pair really is against q (their
equation 13).  The floor for a run of N letters is the least total over q,
reached at q = the run's average, which makes the total N times the entropy
of the average pair given its island.

Checked here, with two letters a and b, each one time in two:
  1. "has not seen a b": doubling the run adds one bit, so the floor is the
     logarithm of the length plus a constant, and the cost per letter goes to
     nothing;
  2. the closed form against a direct search over the one guess that matters;
  3. a guess allowed to change with the count of letters so far (a counter as
     long as the run) pays a bounded total, with no logarithm;
  4. "the last letter was an a", which writes over its state at every letter,
     pays close to one bit per letter for good.
"""
from math import log2

fails = []
LETTERS = ('a', 'b')

def floor_bits(step, start, n_states, N, per_step_guess=False):
    """Least total over a run of N letters, in bits."""
    law = [0.0] * n_states; law[start] = 1.0
    avg = {}                                   # run total of the chance of each (letter, state before)
    total_clocked = 0.0
    for _ in range(N):
        pairs = {(x, s): 0.5 * law[s] for x in LETTERS for s in range(n_states) if law[s] > 0}
        if per_step_guess: total_clocked += cond_entropy(pairs, step)
        for z, w in pairs.items(): avg[z] = avg.get(z, 0.0) + w
        nxt = [0.0] * n_states
        for (x, s), w in pairs.items(): nxt[step(x, s)] += w
        law = nxt
    return total_clocked if per_step_guess else cond_entropy(avg, step)

def cond_entropy(weights, step):
    """Sum over islands of weight times the entropy of the pair inside its island (weights need not sum to 1)."""
    island = {}
    for (x, s), w in weights.items(): island.setdefault((x, step(x, s)), []).append(w)
    out = 0.0
    for ws in island.values():
        tot = sum(ws)
        out += sum(-w * log2(w / tot) for w in ws if w > 0)
    return out

seen_b = lambda x, s: 1 if (s == 1 or x == 'b') else 0      # state 1: a b has come; it stays
last_a = lambda x, s: 1 if x == 'a' else 0                  # state: was the last letter an a

# 1. the logarithm, with coefficient one
F = {N: floor_bits(seen_b, 0, 2, N) for N in (64, 128, 256, 512, 1024, 2048, 4096)}
for N in (64, 128, 256, 512, 1024, 2048):
    if abs((F[2 * N] - F[N]) - 1.0) > 0.05: fails.append(('doubling adds one bit', N, F[2 * N] - F[N]))
const = F[4096] - log2(4096)
if not (0.0 < const < 1.0): fails.append(('the constant', const))
if F[4096] / 4096 > 0.01: fails.append(('per letter goes to nothing', F[4096] / 4096))

# 2. the closed form against a direct search over the guess "this b is the first b"
def direct(N, q0):
    tot, no_b_yet = 0.0, 1.0
    for _ in range(N):
        tot += 0.5 * (-(no_b_yet * log2(q0) + (1 - no_b_yet) * log2(1 - q0)))
        no_b_yet *= 0.5
    return tot
for N in (64, 512):
    best = min(direct(N, k / 100000.0) for k in range(1, 20000))
    if abs(best - F[N]) > 1e-3: fails.append(('search agrees with the closed form', N, best, F[N]))

# 3. a counter as long as the run: bounded, no logarithm
G = {N: floor_bits(seen_b, 0, 2, N, per_step_guess=True) for N in (64, 4096)}
if G[4096] > 2.0 or abs(G[4096] - G[64]) > 1e-9: fails.append(('with a counter', G))

# 4. writing over the state at every letter: about a bit a letter, for good
H = {N: floor_bits(last_a, 0, 2, N) for N in (1024, 2048, 4096)}
for N in (1024, 2048):
    if abs((H[2 * N] - H[N]) / N - 1.0) > 0.01: fails.append(('a bit per letter', N, (H[2 * N] - H[N]) / N))

print('has not seen a b: floor at 1024 letters %.3f bits, at 4096 %.3f; minus log2: %.3f' % (F[1024], F[4096], const))
print('with a counter: %.3f bits at 4096 letters' % G[4096])
print('last letter was an a: %.1f bits at 4096 letters' % H[4096])
print('failures:', len(fails), fails[:5])
