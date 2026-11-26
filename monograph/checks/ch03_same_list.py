"""Chapter three: where the toll, Bennett's rule and the room come to one list.

Every machine with one, two or three states and one or two moves, and every
way of ordering its states into levels that no move ever lowers.  For each
move:
  toll     1 if the move raises the reading from some state, else 0
           (the cheapest list the toll allows)
  bennett  1 if two arrows meet on the move, else 0
           (the cheapest list Bennett's rule allows)
  room     the halvings of the move's biggest pile, rounded up to whole
           binary digits (the room the move needs outside when nothing is
           ever lost and it has to work whatever the outside holds)
Checked on every case: a move that raises the reading has two arrows meet;
and when no pile is bigger than two and no two arrows meet on a move that
raises nothing, the three lists are the same list.  The other way round is
counted too: whenever the toll's list and the room agree, the machine is of
that kind.
"""
from itertools import product

fails = []
cases = same = 0


def orders(n):
    """Every relation on n states that holds of each state with itself and follows a chain."""
    pairs = [(a, b) for a in range(n) for b in range(n) if a != b]
    for bits in product((0, 1), repeat=len(pairs)):
        le = {(a, a) for a in range(n)} | {p for p, bit in zip(pairs, bits) if bit}
        if all((a, c) in le for (a, b) in le for (b2, c) in le if b == b2):
            yield le


def digits(pile):
    d = 0
    while 2 ** d < pile:
        d += 1
    return d


for n in (1, 2, 3):
    maps = list(product(range(n), repeat=n))
    for k in (1, 2):
        for moves in product(maps, repeat=k):
            piles = [max(m.count(t) for t in range(n)) for m in moves]
            for le in orders(n):
                if any((s, m[s]) not in le for m in moves for s in range(n)):
                    continue                      # some move lowers this reading
                cases += 1
                raises = [any((m[s], s) not in le for s in range(n)) for m in moves]
                toll = [1 if r else 0 for r in raises]
                bennett = [1 if p >= 2 else 0 for p in piles]
                room = [digits(p) for p in piles]
                if any(r and p < 2 for r, p in zip(raises, piles)):
                    fails.append('a move raises the reading with no two arrows meeting')
                kind = all(p <= 2 for p in piles) and all(r for r, p in zip(raises, piles) if p >= 2)
                if kind:
                    same += 1
                    if not (toll == bennett == room):
                        fails.append('the three lists differ on a machine of that kind')
                if (toll == room) != kind:
                    fails.append('toll and room agree off that kind, or differ on it')

print('machines with a reading no move lowers:', cases, '| of that kind:', same)
print('failures:', len(fails), sorted(set(fails))[:10])
