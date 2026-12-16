"""Compare block concatenation to the unrestricted clock, including impossibility."""
from blocks import D, crossed


def compare():
    cases = 0
    for (h, s), rows in sorted(D.items()):
        if h < 3:
            continue
        for e, row in sorted(rows.items()):
            if e:
                prediction = crossed(h, s, e)
                if prediction != row['clean']:
                    raise ValueError((h, s, e, prediction, row['clean']))
                cases += 1
    return cases


if __name__ == '__main__':
    print(compare(), 'positive budgets agree')
