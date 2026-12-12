"""Synthesize and exhaustively replay classical AND-tree schedules with borrowed bits."""

from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path


# A leaf is None. Replacing a complete subtree by one leaf preserves its position.
LEAF = None
PAIR = (LEAF, LEAF)


def balanced(height):
    tree = LEAF
    for _ in range(height):
        tree = (tree, tree)
    return tree


def cuts(tree, path=()):
    if tree is not LEAF:
        if path:
            yield path, tree
        for index, child in enumerate(tree):
            yield from cuts(child, path + (index,))


def replace(tree, path, leaf):
    if not path:
        return leaf
    children = list(tree)
    index = path[0]
    children[index] = replace(children[index], path[1:], leaf)
    return tuple(children)


@dataclass(frozen=True)
class Plan:
    cost: int
    cut: tuple = ()
    dirty: bool = False
    steps: tuple = ()


@lru_cache(None)
def plan(tree, clean, dirty, marks):
    if tree == PAIR:
        return Plan(1)
    best = None
    for path, subtree in cuts(tree):
        remaining = replace(tree, path, LEAF)
        for use_dirty in (False, True):
            if (dirty if use_dirty else clean) == 0:
                continue
            c, d = clean - int(not use_dirty), dirty - int(use_dirty)
            # Compute a partial AND into the temp. While computing it the eventual
            # destination may be borrowed, provided its initial content is restored.
            jobs = {"A": (subtree, c, d+1), "B": (remaining, c, d)}
            patterns = ["ABAB"] if use_dirty else ["ABA"]
            if marks and not use_dirty:
                patterns.append("ABR")
            for pattern in patterns:
                # One paid reset may be allocated to any one child call or used here.
                allocations = range(-1, len(pattern)) if marks and "R" not in pattern else [-1]
                for paid in allocations:
                    steps = []
                    for i, op in enumerate(pattern):
                        child = Plan(1) if op == "R" else plan(*jobs[op], int(i == paid))
                        if child is None:
                            break
                        steps.append((op, child))
                    else:
                        cost = sum(child.cost for _, child in steps)
                        if best is None or cost < best.cost:
                            best = Plan(cost, path, use_dirty, tuple(steps))
    return best


def emit(recipe, tree, target, clean, dirty):
    if not recipe.cut:
        left, right = tree
        assert isinstance(left, int) and isinstance(right, int)
        yield (left, right, target)
        return
    if recipe.dirty:
        temp, *dirty = dirty
    else:
        temp, *clean = clean
    subtree = tree
    for i in recipe.cut:
        subtree = subtree[i]
    rest = replace(tree, recipe.cut, temp)
    for op, child in recipe.steps:
        if op == "R":
            yield (temp,)
        elif op == "A":
            yield from emit(child, subtree, temp, clean, [*dirty, target])
        else:
            yield from emit(child, rest, target, clean, dirty)


def experiment(inputs, blank, borrowed, marks):
    # blank includes the root destination. Check even an unknown initial destination.
    data = list(range(inputs))
    level = data
    while len(level) > 1:
        level = list(zip(level[::2], level[1::2]))
    output = inputs
    clean = list(range(output + 1, inputs + blank))
    dirty = list(range(inputs + blank, inputs + blank + borrowed))
    recipe = plan(balanced(inputs.bit_length()-1), len(clean), borrowed, marks)
    if recipe is None:
        return None
    gates = list(emit(recipe, level[0], output, clean, dirty))
    result = verify(data, output, clean, dirty, gates)
    assert result[1] <= marks and len(gates) == recipe.cost
    return result


def verify(data, output, clean, dirty, gates):
    # Each bit position in a Python integer is one assignment of inputs,
    # borrowed wires, and the initial output. Generate the periodic bit columns.
    cases = 1 << (len(data) + len(dirty) + 1)
    ones = (1 << cases) - 1
    def column(bit):
        block = 1 << bit
        return (ones // ((1 << block) + 1)) << block
    state = {wire: column(i) for i, wire in enumerate([*data, output, *dirty])}
    state.update(dict.fromkeys(clean, 0))
    expected = state.copy()
    product = ones
    for i in data:
        product &= state[i]
    expected[output] ^= product
    resets = 0
    for gate in gates:
        assert gate[-1] not in data
        if len(gate) == 1:
            state[gate[0]] = 0
            resets += 1
        else:
            a, b, dest = gate
            assert len({a,b,dest}) == 3
            state[dest] ^= state[a] & state[b]
    assert state == expected
    return len(gates) - resets, resets, cases


if __name__ == "__main__":
    # Four-input AND can be reassociated. Use OUT as temporary room as well.
    # U XORs x0*x1*x2 into C while restoring the incoming value of OUT.
    output, catalyst = 4, 5
    u = [(0, 1, output), (output, 2, catalyst)] * 2
    flip = [(catalyst, 3, output)]
    print("Four inputs, one borrowed, reassociation:", verify(
        list(range(4)), output, [], [catalyst], u + flip + u + flip))
    print("inputs blank(includes output) borrowed reset-budget: (Toffolis, resets, cases)")
    for inputs, blank, borrowed in [(16, 5, 0), (16, 5, 1), (16, 6, 0)]:
        for marks in range(2):
            print(inputs, blank, borrowed, marks, experiment(inputs, blank, borrowed, marks), flush=True)

    for name, count in [("balanced", 56), ("regrouped", 54)]:
        source = Path(__file__).with_name(f"and16-{name}.ccx")
        gates = [tuple(map(int, line.split())) for line in source.read_text().splitlines()]
        assert len(gates) == count and all(len(gate) == 3 for gate in gates)
        result = verify(range(16), 16, range(17, 21), [], gates)
        print(f"Five writable wires, no loan, {name}:", result)
