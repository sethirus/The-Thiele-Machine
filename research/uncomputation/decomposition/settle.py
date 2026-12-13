"""Exact search for the settle-and-forget game on a dependency graph.

Nodes 1..N, each with a list of required predecessors (an empty list means it
reads only the glued input).  A board is a set of held nodes, at most S of them.

  place v   : v not held, all preds of v held, a free slot      (1 tick, free)
  lift v    : v held, all preds held                            (1 tick, free)
  wipe v    : v held, some pred missing                         (1 tick, 1 mark)
  commit    : target t held, record blank                       (1 tick, toll 1)
              mode 'copy': record := value of t, board unchanged
              mode 'move': record := value of t, t leaves the board
Goals:
  'reach' : t held (no record)            -- the book's reach
  'slot'  : board == {t} (no record)      -- the book's clean finish
  'copy'  : record written, board empty
  'move'  : record written, board empty

dist(goal, M) = least ticks with at most M marks (and exactly one commit for
copy/move), or None.  States are (board, record, marks); breadth first search.
"""
from collections import deque
import functools


def chain(n):
    return [[]] + [[i - 1] for i in range(2, n + 1)], n          # preds of node i at index i-1


def tree(h):
    # heap numbering 1..N, root 1, children 2v, 2v+1; leaves have no preds
    N = 2 ** (h + 1) - 1
    preds = []
    for v in range(1, N + 1):
        preds.append([] if 2 * v > N else [2 * v, 2 * v + 1])
    return preds, 1


def search(preds, t, S, Mmax, goal, input_in_room=False):
    """input_in_room: the input is node 0, starts held in one of the S slots,
    can never be placed again, and lifting it is always a wipe (one mark).
    Nodes whose pred list is empty read the input: with input_in_room they
    need it held (bit 0); otherwise the input is glued and always there."""
    N = len(preds)
    sh = 1 if input_in_room else 0
    if input_in_room:
        pm = [sum(1 << p for p in ps) if ps else 1 for ps in preds]
    else:
        pm = [sum(1 << (p - 1) for p in ps) for ps in preds]
    tb = 1 << (t - 1 + sh)
    start = (1 if input_in_room else 0, 0, 0)
    dist = {start: 0}
    dq = deque([start])
    best = [None] * (Mmax + 1)          # best[m] = least ticks to goal using exactly m marks (first found)
    while dq:
        st = dq.popleft()
        b, r, m = st
        d = dist[st]
        if goal == 'reach':
            ok = bool(b & tb)
        elif goal == 'slot':
            ok = (b == tb)
        else:
            ok = (r == 1 and b == 0)
        if ok and best[m] is None:
            best[m] = d
        cnt = bin(b).count('1')
        nxt = []
        if input_in_room and (b & 1) and m < Mmax:
            nxt.append((b ^ 1, r, m + 1))
        for v in range(1, N + 1):
            bit = 1 << (v - 1 + sh)
            have = (b & pm[v - 1]) == pm[v - 1]
            if b & bit:
                if have:
                    nxt.append((b ^ bit, r, m))
                elif m < Mmax:
                    nxt.append((b ^ bit, r, m + 1))
            elif have and cnt < S:
                nxt.append((b | bit, r, m))
        if goal in ('copy', 'move') and r == 0 and (b & tb):
            nxt.append((b if goal == 'copy' else b ^ tb, 1, m))
        for ns in nxt:
            if ns not in dist:
                dist[ns] = d + 1
                dq.append(ns)
    # least ticks with at most M marks
    out, cur = [], None
    for m in range(Mmax + 1):
        if best[m] is not None and (cur is None or best[m] < cur):
            cur = best[m]
        out.append(cur)
    return out


@functools.lru_cache(None)
def chain_table(n, S, Mmax, goal, input_in_room=False):
    preds, t = chain(n)
    return tuple(search(preds, t, S, Mmax, goal, input_in_room))


def least_marks(tab):
    for m, x in enumerate(tab):
        if x is not None:
            return m
    return None


def frontier(tab):
    """marks:ticks where the time drops"""
    out, last = [], None
    for m, x in enumerate(tab):
        if x is not None and (last is None or x < last):
            out.append((m, x)); last = x
    return out
