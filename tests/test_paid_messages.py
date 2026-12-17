"""Reconstruct receipts and interventions. Exercise both directions of the verdict."""
import gzip
import json
from collections import Counter

import pytest

from research.pointer.paid import replay as study


def data():
    return json.loads(gzip.decompress(study.ARCHIVE.read_bytes()))


def test_all_payments_and_no_changed_command():
    saved = data()
    report = study.replay(saved)
    assert len(saved) == 36
    for table, n in zip([*report['matches'], report['pooled']], (8, 8, 16), strict=True):
        assert table['registered'] == dict(N=n, k=0, f=n, u=0, T=n, p=0, q=n, r=0,
                                           revised='fail', **dict.fromkeys(('2a', '2b', '2c'), 'fail'))
        assert table['conservative'] == dict(N=n, k=0, f=0, u=n, T=n, p=0, q=0, r=n,
                                             revised='unknown', **dict.fromkeys(('2a', '2b', '2c'), 'unknown'))
    for row in report['rows']:
        assert row['fee'] == 1 and row['block'] and row['first'] and row['teammate']
        assert row['round'] == row['block'][0]
        assert set(row['contrasts']) == {'message', 'fee'}
        assert all(x == ('fail', None) for x in row['contrasts'].values())


def test_direct_line_comparison_without_using_the_scorer():
    saved = data()
    for side in range(2):
        lines = saved[f'{side}-control']['trace'].splitlines()
        assert lines == saved[f'{side}-repeat']['trace'].splitlines()
        payments = [l.split() for l in lines if l.startswith('P ') and int(l.split()[1]) <= 12][:8]
        assert len(payments) == 8
        totals = Counter()
        for _, _, payer, robot, key, bid, debit, payload in payments:
            assert debit == bid == '1'
            assert payload != '0_0_0_0_0_0_0'
            for field, replacement in [('message', '1 0_0_0_0_0_0_0'), ('fee', '2 ' + payload)]:
                # Construct every expected trace line directly from the untouched match.
                expected = []
                for line in lines:
                    expected.append(line)
                    words = line.split()
                    if words[0] == 'R' and key in words[5:]:
                        if words[2] != payer:
                            expected.append(f'X {key} {replacement}')
                            totals[field] += 1
                        elif words[3] != robot and field == 'message':
                            totals['team'] += 1
                assert expected == saved[f'{side}-{key}-{field}']['trace'].splitlines()
        assert totals == {'message': 48, 'fee': 48, 'team': (52, 54)[side]}


@pytest.mark.parametrize('change', ['debit', 'edition', 'substitute', 'cut', 'party', 'prefix', 'extra', 'control'])
def test_corruption_cannot_support_a_negative(change):
    saved = data()
    trial = saved['0-1-message']
    if change == 'extra':
        saved['2-control'] = trial
    elif change == 'control':
        saved['0-repeat']['trace'] = ''
    elif change == 'cut':
        trial['trace'] = trial['trace'].split('E 30')[0]
    else:
        before, after = {
            'debit': ('P 1 A 0 1 1 1 ', 'P 1 A 0 1 1 0 '),
            'edition': ('B 1 3 1 2 4', 'B 1 1 3 2 4'),
            'substitute': ('X 1 1 0_', 'X 1 1 2_'),
            'party': ('R 2 B 1 ', 'R 2 A 1 '),
            'prefix': ('[MINER, SOUTHEAST]', '[MINER, NORTH]'),
        }[change]
        assert before in trial['trace']
        trial['trace'] = trial['trace'].replace(before, after, 1)
    with pytest.raises(ValueError):
        study.replay(saved)


def test_only_the_receiving_party_can_supply_a_positive():
    saved = data()
    trial = saved['0-1-message']
    lines = trial['trace'].splitlines()
    start = next(i for i, l in enumerate(lines) if l.startswith('X '))
    for party in ('A', 'B'):
        i = next(i for i, l in enumerate(lines) if i > start and l.startswith('C ')
                 and l.split()[2] == party and l.split()[4] != 'submitTransaction')
        trial['trace'] = '\n'.join(lines[:i] + [f'C {lines[i].split()[1]} {party} {lines[i].split()[3]} resign []']
                                   + lines[i+1:]) + '\n'
        report = study.replay(saved)
        assert report['pooled']['registered']['p'] == int(party == 'B')
        assert report['rows'][0]['result'] == ('pass' if party == 'B' else 'fail')
    trial['log'] += '\nException\n'
    assert study.replay(saved)['pooled']['registered']['r'] == 1


def test_empty_tie_unknown_strict_majority_and_minority():
    assert study.score([]) == dict(T=0, N=0, result='empty')
    tie = study.score(['pass', 'fail'])
    assert (tie['2a'], tie['2b'], tie['2c']) == ('fail', 'fail', 'pass')
    assert study.score(['pass', 'unknown'])['revised'] == 'unknown'
    assert study.score(['pass', 'unknown', 'pass'])['revised'] == 'pass'
    assert study.score(['unknown', 'fail'])['revised'] == 'fail'
    p = study.Payment('A', 1, 1, 2147483647, (0,)*7)
    assert study.change(7, p, 'message') == 'X 7 2147483647 1_1_1_1_1_1_1'
    assert study.change(7, p, 'fee') == 'X 7 2147483646 0_0_0_0_0_0_0'
