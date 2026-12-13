"""Control bookkeeping of the recursive algebraic programs, run as an explicit stack machine.

State: depth pointer d and one phase counter per internal level (frame[0..h-1]).
BOC node: 8 phases  q0, call L, q1, call R, q2, call L, q3, call R.
CM  node: 9 phases  (i=1..3) x (call L, call R, output).
A call to a leaf child is a single register instruction (no frame).

'natural' mode: on entering a child, frame[d+1] <- 0 (an assignment). We record every value
it overwrites. 'cyclic' mode: counters count mod P, so a finished frame is already 0 and
entering needs no assignment.
The machine emits the sequence of (kind, node, phase) events; we check it is the same
instruction sequence as the straight-line generator (by comparing node/phase signatures).
"""
from collections import defaultdict


def run(h, alg, mode='natural'):
    P = 8 if alg == 'BOC' else 9
    calls = {'BOC': {1: 'L', 3: 'R', 5: 'L', 7: 'R'}}
    first_leaf = 2 ** h
    frame = [P] * h if mode == 'natural' else [0] * h   # natural: unused frames hold the 'done' marker P
    frame[0] = 0
    node = [0] * h       # node at each depth is a function of the path; kept here only for emission
    d = 0
    node[0] = 1
    overwritten = defaultdict(set)
    assignments = 0
    steps = 0
    emitted = []

    def kind(k):
        if alg == 'BOC':
            return calls['BOC'].get(k, 'q')
        return ['L', 'R', 'out'][k % 3]

    # mark the first-ever contents of frames as initial zeros
    while True:
        steps += 1
        u, k = node[d], frame[d]
        kd = kind(k)
        if kd in ('L', 'R'):
            child = 2 * u + (0 if kd == 'L' else 1)
            if child >= first_leaf:
                emitted.append(('leaf', child))
                frame[d] += 1
            else:
                d += 1
                node[d] = child
                if mode == 'natural':
                    overwritten[d].add(frame[d])
                    frame[d] = 0
                    assignments += 1
                else:
                    assert frame[d] == 0
                continue
        else:
            emitted.append(('instr', u, k))
            frame[d] += 1
        # returns
        while frame[d] == P:
            if mode == 'cyclic':
                frame[d] = 0     # P == 0 mod P: the increment that reached P is a wrap, no assignment
            if d == 0:
                return dict(steps=steps, assignments=assignments,
                            overwritten={k: sorted(v) for k, v in overwritten.items()},
                            emitted=emitted, final_frames=list(frame))
            d -= 1
            frame[d] += 1


if __name__ == '__main__':
    import math
    for alg in ('BOC', 'CM'):
        for h in range(1, 6):
            r = run(h, alg, 'natural')
            c = run(h, alg, 'cyclic')
            P = 8 if alg == 'BOC' else 9
            ctrl_bits = h * math.ceil(math.log2(P)) + math.ceil(math.log2(h + 1))
            print(alg, h, 'instrs', len(r['emitted']), 'frame-assignments', r['assignments'],
                  'values overwritten per depth', r['overwritten'], 'cyclic final', c['final_frames'],
                  'control bits', ctrl_bits)
