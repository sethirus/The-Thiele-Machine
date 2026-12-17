"""Three borrowed bits. A partial call leaves the right value on the last bit."""
from .regprog import Program, boc_q, leaf_add


def costs(h):
    if h < 0:
        raise ValueError("negative height")
    clean = partial = 1
    for _ in range(h):
        clean, partial = 4 + 4*partial, 4 + 2*partial + clean
    return clean, partial


def generate(tree, partial=False):
    program = Program(3, 2, "Partial child calls")
    program.trace = []

    def emit(v, target, fn, reads):
        program.trace.append(v)
        program.emit(('add', target, fn, reads))

    def visit(v, t, x, y, leave):
        if tree.is_leaf(v):
            emit(v, t, leaf_add(tree, v), ())
            return
        for stage in range(4):
            emit(v, t, boc_q(v, x, y, stage), (x, y))
            if stage in (0, 2):
                visit(2*v, x, y, t, True)
            elif stage == 1 or not leave:
                visit(2*v+1, y, x, t, not leave)

    visit(1, 0, 1, 2, partial)
    return program
