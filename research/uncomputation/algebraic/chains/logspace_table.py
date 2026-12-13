"""Exact room and operation counts of the Euler-tour programs (logspace.py) beside the other zero-erasure
methods, for chains of n steps over k values.  Counts come from the generator's formulas, which
verify_logspace.py checks against the generated programs.  Prints markdown."""
import math
import logspace as ls
import onebit


def tour_counts(n, k, model):
    p = ls.params(n, k)
    b, L, wD = p['b'], p['L'], p['wD']
    if model == 'general':
        return wD + 2 * b, L * (n + 2) + 1
    return 2 * wD + 2 * b, L * (2 * n + 2) + 1


def check_formulas():
    for n in range(1, 12):
        for k in (2, 3, 4, 5, 8, 9):
            for model in ('general', 'strict'):
                c = ls.gen(n, k, model).counts()
                assert (c['room_bits'], c['ops']) == tour_counts(n, k, model), (n, k, model)


def fmt(x):
    return f'{x:,}' if x < 10 ** 7 else f'{x:.2e}'


if __name__ == '__main__':
    check_formulas()
    print('Formulas checked against generated programs for n = 1..11, k in {2,3,4,5,8,9}.\n')
    print('| n | k | b | tour, catalytic set: bits / ops | tour, additions only: bits / ops | '
          'reversible pebbling: least bits | one-bit algebra: bits / ops |')
    print('|---|---|---|---|---|---|---|')
    for k in (2, 4, 16, 256):
        for j in (3, 6, 10, 16, 20):
            n = 2 ** j
            b = max(1, math.ceil(math.log2(k)))
            g = tour_counts(n, k, 'general')
            s = tour_counts(n, k, 'strict')
            peb = b * math.ceil(math.log2(n + 1))
            if k == 2:
                ob = f'3 / {fmt(onebit.count_ops(2, n, "aff"))}'
            elif k == 4:
                ob = f'{b + 1} / {fmt(onebit.count_ops(4, n, "mat"))}'
            else:
                ob = f'{b + 1} / ~n^{2 + b}'
            print(f'| {fmt(n)} | {k} | {b} | {g[0]} / {fmt(g[1])} | {s[0]} / {fmt(s[1])} | {peb} | {ob} |')
    print()
    print('Least n at which the tour uses fewer bits than reversible pebbling\'s least room, b * ceil(log2(n+1)):')
    for b in (2, 3, 4, 5, 6, 8, 10, 16, 20):
        res = []
        for model in ('general', 'strict'):
            hit = None
            for lg in range(2, 400):
                n = 2 ** (lg - 1)           # least n with ceil(log2(n+1)) = lg
                room = (3 * b + 2 + lg) if model == 'general' else (4 * b + 4 + 2 * lg)
                if room < b * lg:
                    hit = lg; break
            res.append('never' if hit is None else f'n >= 2^{hit - 1}')
        print(f'- b = {b}: catalytic set {res[0]}; additions only {res[1]}')


def measured_table():
    """markdown table of the recorded verification runs"""
    import json, os
    rows = []
    for tag in ('exhaustive', 'random'):
        f = f'results_logspace_{tag}.json'
        if os.path.exists(f):
            rows += json.load(open(f))['results']
    out = ['| set | n | k | room bits (registers) | operations | erasures | cases checked | mode |',
           '|---|---|---|---|---|---|---|---|']
    for r in rows:
        regs = ' + '.join(f'{k}:{v}' for k, v in r['widths'].items())
        mode = r['mode'] if not r['mode'].startswith('clean+') else r['mode'].replace('clean+ ', 'zero start, plus ')
        out.append(f"| {'catalytic' if r['model'] == 'general' else 'additions'} | {r['n']} | {r['k']} | "
                   f"{r['room_bits']} ({regs}) | {r['ops']:,} | {r['erasures']} | {r['cases']:,} | {mode} |")
    return '\n'.join(out)


if __name__ == '__main__' and 'measured' in __import__('sys').argv:
    print(measured_table())
