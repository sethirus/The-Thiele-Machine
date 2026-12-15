"""Compile the chain tour to fixed-address bit flips. No runtime table callbacks.

Integer addresses name individual bits. Registers precede the read-only input.
The interpreter uses packed columns, one independent run per lane.
"""
from dataclasses import dataclass


def match(bits, value):
    return [(bit, (value >> i) & 1) for i, bit in enumerate(bits)]


@dataclass(frozen=True)
class Tour:
    n: int
    k: int

    def __post_init__(self):
        if self.n < 1 or self.k < 2:
            raise ValueError("expected n >= 1 and k >= 2")

    @property
    def b(self):
        return (self.k - 1).bit_length()

    @property
    def w(self):
        return self.b + self.n.bit_length() + 2

    @property
    def room(self):
        return self.w + 2 * self.b + 2

    @property
    def size(self):
        return self.room + self.b * (1 + self.n * self.k)

    def bits(self, start):
        return range(start, start + self.b)

    def flip(self, t, tests):
        """Conjoin literals via the four products on three borrowed wires."""
        def emit(t, a, b, literals):
            if len(literals) <= 1:
                yield (t, *literals)
                return
            mid = len(literals) // 2
            for _ in range(2):
                yield t, (a, 1), (b, 1)
                yield from emit(a, b, t, literals[:mid])
                yield t, (a, 1), (b, 1)
                yield from emit(b, t, a, literals[mid:])
        yield from emit(t, self.room - 2, self.room - 1, tests)

    def exchange(self, src, dst, tests):
        """Exchange two dart codes on side one, optionally testing an input."""
        path = []
        x = 2 * src + 1
        for i in range(1, self.w):
            if ((x >> i) ^ (dst >> (i - 1))) & 1:
                fixed = match(range(self.w), x)
                del fixed[i]
                path.append((i, fixed + tests))
                x ^= 1 << i
        for t, literals in path + path[-2::-1]:
            yield from self.flip(t, literals)

    def turns(self):
        K = 1 << self.b
        for j in range(self.n):
            for z in range(K):
                hub = 2 * ((j + 1) * K + z) + 1
                for y in range(K):
                    if y >= self.k:
                        if y != z:
                            continue
                        tests = []
                    else:
                        word = 1 + j * self.k + y
                        tests = match(self.bits(self.room + self.b * word), z)
                    yield hub, 2 * (j * K + y), tests
        hook = 2 * self.n * K
        for child in range(hook + 2, 1 << (self.w - 1), 2):
            yield hook, child, []

    def walk(self):
        turns = list(self.turns())
        for args in reversed(turns):
            yield from self.exchange(*args)
        yield (1,)  # reverse direction
        yield (0,)  # exchange sides
        for args in turns:
            yield from self.exchange(*args)
        yield (0,)

    def increment(self, word, tests, subtract=False):
        for j in reversed(range(len(word))):
            yield from self.flip(word[j], tests + [(i, int(not subtract)) for i in word[:j]])

    def readings(self):
        K = 1 << self.b
        C, O = self.bits(self.w), self.bits(self.w + self.b)
        # Only one of the first K address tests can match the input.
        for y in range(K + 1):
            bell = y == K
            place = self.n * K if bell else y
            for p in (0, 1):
                tests = match(range(self.w), 4 * place + 2 + p)
                if not bell:
                    tests += match(self.bits(self.room), y)
                for i, bit in enumerate(C):
                    yield from self.increment(O[i:], tests + [(bit, 1)], bell ^ bool(p))
        yield from self.increment(C, [(1, 1)] + match(range(2 + self.b, self.w), self.n))

    def finish(self):
        yield from self.increment(self.bits(self.w + self.b), [(0, 1)])

    def run(self, state):
        if len(state) != self.size:
            raise ValueError("wrong width")
        step = list(self.readings()) + list(self.walk())
        for _ in range(1 << (self.w - 1)):
            execute(state, step)
        execute(state, self.finish())


def execute(state, gates):
    """Columns are Python integers. Bit j in every column belongs to lane j.
    Use a mask to unpack finitely many lanes after an unconditional NOT.
    """
    for t, *literals in gates:
        change = -1
        for i, want in literals:
            change &= state[i] if want else ~state[i]
        state[t] ^= change


def flip_cost(tests):
    """Exact size of a balanced borrowed-bit conjunction without emitting it."""
    if tests <= 1:
        return 1
    # At the penultimate depth all groups have either one or two tests.
    m = 1 << ((tests - 1).bit_length() - 1)
    return (4 * (m*m - 1)) // 3 + m * (2*m - tests + 8*(tests - m))


def gate_count(tour):
    """Number of primitive flips, including both sides and the final repair."""
    b, w, n, k = tour.b, tour.w, tour.n, tour.k
    K, L = 1 << b, 1 << (w - 1)

    def exchange(src, dst, extra):
        distance = (src ^ dst).bit_count()
        return (2*distance - 1)*flip_cost(w - 1 + extra)

    # Layer j of the fixed circuit tests all k real children for every
    # parent, plus one unconditional exchange per padded child.
    rotation = 0
    for j in range(n):
        for z in range(K):
            up = 2*((j+1)*K+z)+1
            rotation += sum(exchange(up, 2*(j*K+y), b) for y in range(k))
            if z >= k:
                rotation += exchange(up, 2*(j*K+z), 0)
    hook = 2*n*K
    rotation += sum(exchange(hook, child, 0) for child in range(hook+2, L, 2))

    def weighted_add(extra):
        # A carry of length j occurs in the b-j suffixes of length > j.
        return sum((b-j)*flip_cost(w+extra+1+j) for j in range(b))

    read = 2*(K*weighted_add(b) + weighted_add(0))
    bells = sum(flip_cost(w-b-1+j) for j in range(b))
    repair = sum(flip_cost(1+j) for j in range(b))
    return L*(read + bells + 2*rotation + 3) + repair
