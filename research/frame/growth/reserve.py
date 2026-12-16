"""The two-ticket family and its least integer reserve. Run as a module."""
from ..button_room import Desk


def family(m):
    if type(m) is not int or m < 2:
        raise ValueError("Use an integer m >= 2")
    shut = m+2
    piles = [(m+1,), (0, m, m+1)] + [(i-2, i-1) for i in range(2, m+2)]
    buttons = tuple(tuple(shut if x == i else i if x in sources else x
                          for x in range(shut+1)) for i, sources in enumerate(piles))
    return Desk(shut+1, frozenset(range(shut+1)), buttons, (2,)*shut)


def least(m):
    if type(m) is not int or m < 2:
        raise ValueError("Use an integer m >= 2")
    a = (2**(m+1) + (-1)**m)//3
    row = [a, a+2**m]
    for _ in range(m):
        row.append((row[-2]+row[-1])//2)
    return tuple(row + [row[1]])


if __name__ == "__main__":
    for m in (2, 3, 4, 8, 20):
        desk, row = family(m), least(m)
        if desk.step(row) != row or max(row) > 3 * min(row):
            raise ArithmeticError("The proposed reserve failed")
        print(f"{desk.n} places, {max(row):,} settings. Fractional fit within 3.")
