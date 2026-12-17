"""Replay the registered paid-message contrasts from the engine traces."""
import argparse
from collections import Counter
from dataclasses import dataclass
from itertools import zip_longest
import gzip
import json
from pathlib import Path
import re

if __package__:
    from .instrument import BOTS, COMMANDS
else:
    from instrument import BOTS, COMMANDS

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE/'observations.json.gz'


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


@dataclass(frozen=True)
class Payment:
    team: str
    robot: int
    time: int
    fee: int
    words: tuple


def change(key, payment, probe):
    fee, words = payment.fee, payment.words
    if probe == 'message':
        words = (int(not any(words)),) * 7
    elif probe == 'fee':
        fee += 1 if fee < 2147483647 else -1
    else:
        raise ValueError(probe)
    return f"X {key} {fee} " + '_'.join(map(str, words))


def trace(lines, target=None, probe=None):
    """Validate all 30 rounds. A read must match its entire block in order."""
    paid, waiting, blocks, robots = {}, set(), {}, {}
    reads, actions = [], []
    tick = 1
    expected = None
    for number, line in enumerate(lines, 1):
        if expected:
            require(line == expected, (number, expected, line))
            expected = None
            continue
        kind, time, *fields = line.split()
        require(int(time) == tick <= 30, (number, tick, line))
        if kind == 'E':
            require(tick in blocks and not fields, line)
            tick += 1
            continue
        require(tick not in blocks, line)
        if kind == 'B':
            keys = tuple(map(int, fields))
            require(len(keys) == len(set(keys)) == min(7, len(waiting)), line)
            require(waiting.issuperset(keys), line)
            waiting.difference_update(keys)
            costs = [paid[k].fee for k in keys]
            require(costs == sorted(costs, reverse=True), line)
            require(all(paid[k].fee <= costs[-1] for k in waiting), line)
            blocks[tick] = keys
            continue
        team, who, *args = fields
        robot = int(who)
        require(team in ('A', 'B', 'NEUTRAL') and robots.setdefault(robot, team) == team, line)
        if kind == 'C':
            require(args[0] in COMMANDS and line.endswith(']'), line)
            actions.append((number, team, line))
        elif kind == 'P':
            key, fee, debit = map(int, args[:3])
            words = tuple(map(int, args[3].split('_')))
            require(len(args) == 4 and len(words) == 7 and key == len(paid)+1, line)
            require(team != 'NEUTRAL' and 0 < fee == debit, line)
            require(all(-(2**31) <= w < 2**31 for w in words), line)
            command = f"C {tick} {team} {robot} submitTransaction [{list(words)}, {fee}]"
            require(number > 1 and lines[number-2] == command, line)
            paid[key] = Payment(team, robot, tick, fee, words)
            waiting.add(key)
        elif kind == 'R':
            block, *keys = map(int, args)
            require(team != 'NEUTRAL' and 1 <= block < tick and blocks[block] == tuple(keys), line)
            for key in keys:
                reads.append((key, number, team, robot, tick, block))
                if key == target and team != paid[key].team:
                    expected = change(key, paid[key], probe)
        else:
            raise ValueError(line)
    require(tick == 31 and expected is None, 'unfinished trace')
    return paid, blocks, reads, actions


def contrast(base, altered, key, field, receipt, side):
    """Compare commands only after the exact first opposing delivery."""
    pos = receipt[1]
    require(base[:pos] == altered[:pos], 'changed before delivery')
    actual, _, _, actions = trace(base)
    _, _, _, trial = trace(altered, key, field)
    require(altered[pos] == change(key, actual[key], field), 'missing intervention')

    def following(log):
        return [line for i, party, line in log if i > pos and party == side]

    for a, b in zip_longest(following(actions), following(trial)):
        if a != b:
            return ('pass' if a else 'unknown'), [a, b]
    return 'fail', None


def score(results):
    counts = Counter(results)
    p, q, r = [counts[k] for k in ('pass', 'fail', 'unknown')]
    total = len(results)
    require(total == p + q + r, counts)
    if not total:
        return {'N': 0, 'T': 0, 'result': 'empty'}
    majority = 'pass' if 2*p > total else 'fail' if 2*(p+r) <= total else 'unknown'
    return dict(N=total, k=p, f=q, u=r, T=total, p=p, q=q, r=r, revised=majority,
                **{'2a': 'fail' if q else 'unknown' if r else 'pass', '2b': majority,
                   '2c': 'pass' if p else 'unknown' if r else 'fail'})


def summarize(rows):
    return {'registered': score([x['result'] for x in rows]),
            'conservative': score(['unknown' if x['result'] == 'fail' and x['opponent']
                                   else x['result'] for x in rows])}


def replay(data):
    used = set()
    rows, matches = [], []
    for side in range(2):
        def read(name):
            path = f'{side}-{name}'
            used.add(path)
            log = data[path]['log']
            require(f'{BOTS[side]} vs. {BOTS[1-side]} on ALandDivided' in log, path)
            fault = re.search(r'exception|error|because it returned', log, re.I)
            return data[path]['trace'].splitlines(), bool(fault)

        base, fault = read('control')
        require(not fault and (base, False) == read('repeat'), 'unusable controls')
        paid, blocks, reads, _ = trace(base)
        sample = [k for k, pay in paid.items() if pay.time <= 12][:8]
        current = []
        for key in sample:
            pay = paid[key]
            copies = [r for r in reads if r[0] == key and r[3] != pay.robot]
            peers = [r for r in copies if r[2] != pay.team]
            same = [r for r in copies if r[2] == pay.team]
            contrasts = {}
            if peers:
                for field in ('message', 'fee'):
                    altered, fault = read(f'{key}-{field}')
                    contrasts[field] = (('unknown', 'player fault') if fault else
                                        contrast(base, altered, key, field, peers[0], peers[0][2]))
            outcomes = {c[0] for c in contrasts.values()}
            result = 'pass' if 'pass' in outcomes else 'unknown' if 'unknown' in outcomes else 'fail'
            current.append(dict(side=side, key=key, payer=pay.team, sender=pay.robot, round=pay.time,
                                fee=pay.fee, block=next(((i, ks.index(key)+1) for i, ks in blocks.items()
                                                       if key in ks), None),
                                teammate=len(same), opponent=len(peers), first=peers[0] if peers else None,
                                contrasts=contrasts, result=result))
        matches.append(summarize(current))
        rows.extend(current)
    require(used == set(data), 'extra traces')
    return dict(matches=matches, pooled=summarize(rows), rows=rows)


def archive(directory, destination):
    data = {p.stem: dict(log=p.with_suffix('.log').read_text(), trace=p.read_text())
            for p in sorted(directory.glob('*.tsv'))}
    require({p.stem for p in directory.glob('*.log')} == set(data), 'missing trace')
    result = replay(data)
    with destination.open('xb') as f:
        f.write(gzip.compress(json.dumps(data, sort_keys=True).encode(), mtime=0))
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pack', type=Path)
    parser.add_argument('--archive', type=Path, default=ARCHIVE)
    args = parser.parse_args()
    report = archive(args.pack, args.archive) if args.pack else replay(json.loads(gzip.decompress(args.archive.read_bytes())))
    print(json.dumps(report, indent=2))
