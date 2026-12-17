"""Check diminishing savings in the measured ranges and the conditional Coq result."""
from collections import Counter
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from blocks import D, INF, child, crossed, loop
from check_clocks import CASES, HERE, archived, compile_clocks
from load import load

EXTRA = {(5, 12): 8, (6, 9): 26}


def triples(row):
    """Skip the impossible prefix only. Never take a difference against infinity."""
    if not row or any(x < y for x, y in zip(row, row[1:])):
        raise ValueError(('Not a monotone clock', row))
    for i, (a, b, c) in enumerate(zip(row, row[1:], row[2:])):
        if a != INF:
            if a-b < b-c:
                raise ValueError(('Increasing saving', i, a, b, c))
            yield i


def audit():
    raw = (HERE / 'raw.sha256').read_text().splitlines()
    if len(raw) != 278:
        raise ValueError('Wrong archive size')
    for line in raw:
        digest, filename = line.split()
        if sha256((HERE / filename).read_bytes()).hexdigest() != digest:
            raise ValueError(filename)
    totals = Counter()
    for path in sorted((HERE / 'outM').glob('*.txt')):
        costs = []
        for e, line in enumerate(path.read_text().splitlines()):
            start, value = line.split(' M=')
            if start != f'e={e}':
                raise ValueError(path)
            costs.append(INF if value == '-' else int(value))
        totals['return triples'] += len(list(triples(costs)))
        totals['return tables'] += 1

    extra = load(HERE / 'extra_clocks')
    if set(D) != set(CASES) or set(extra) != set(EXTRA):
        raise ValueError('Wrong clock inventory')
    for (h, s), last in (CASES | EXTRA).items():
        rows = extra.get((h, s), D[h, s])
        if set(rows) != set(range(last+1)):
            raise ValueError(('Missing budget', h, s))
        if (h, s) in extra:
            data = (HERE / 'extra_clocks' / archived(h, s).name).read_bytes()
            if not data.startswith(archived(h, s).read_bytes()):
                raise ValueError('Earlier result changed')
        totals['budgets'] += len(rows)
        size = (2 << h) - 1
        for endpoint, floor in [('clean', 2*size-1), ('reach', 2*size-s)]:
            times = [rows[e][endpoint] for e in range(last+1)]
            if times[-1] != floor:
                raise ValueError(('Missing floor', h, s, endpoint))
            starts = list(triples(times))
            totals[endpoint + ' triples'] += len(starts)
            if endpoint != 'clean' or h < 3:
                continue
            # Verify the child ranges used in every split. Only the proven
            # counting floor licenses extension beyond a measured budget.
            for values in ([child(h-1, s, j) for j in range(last)],
                           [loop(h-1, s-1, j) for j in range(last)]):
                list(triples(values))
            for e in range(1, last+1):
                if crossed(h, s, e) != times[e]:
                    raise ValueError(('Split failed', h, s, e))
                totals['splits'] += 1
            totals['positive clean triples'] += sum(e >= 1 for e in starts)
    return dict(totals)


def proof(work):
    (work / 'Marginal.v').write_bytes((HERE / 'Marginal.v').read_bytes())
    report = subprocess.check_output(['coqc', '-q', '-noglob', 'Marginal.v'], cwd=work)
    if report.splitlines() != [b'Closed under the global context'] * 3:
        raise ValueError(report)
    subprocess.run(['coqchk', '-silent', 'Marginal'], cwd=work, check=True)


def search(work):
    compile_clocks(work / 'clocks')
    subprocess.run(['g++', '-std=c++17', '-O3', '-fopenmp', HERE / 'pm4.cpp',
                    '-o', work / 'layers'], check=True)
    for (h, s), budget in EXTRA.items():
        rows = (HERE / 'extra_clocks' / archived(h, s).name).read_bytes()
        for name in ('clocks', 'layers'):
            result = subprocess.run([work / name, str(h), str(s), str(budget)],
                                    stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True,
                                    env={**os.environ, 'OMP_NUM_THREADS': '1'})
            data = result.stdout if name == 'clocks' else result.stderr + result.stdout
            if data != rows:
                raise ValueError((name, h, s, 'Replayed rows differ'))


if __name__ == '__main__':
    if sys.argv[1:] not in ([], ['--search']):
        raise SystemExit('Use --search to rebuild both large graphs and replay the two search orders.')
    print(audit(), flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        proof(Path(tmp))
        if '--search' in sys.argv:
            search(Path(tmp))
