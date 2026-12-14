"""Locate every address in the printed triangle, including its separate blank."""
import pytest


@pytest.mark.parametrize("t", range(15))
def test_every_lamp_picture(t):
    start = {None, (0, 0), (0, 1), (1, 0)}

    def press(x, side):
        if x is None:
            return None
        return x[0] + (side == 0), x[1] + (side == 1)

    def view(x):
        return (False, False) if x is None else (x[0] == 0, x[1] == 0)

    pool = start
    for _ in range(t):
        pool = pool | {press(x, side) for x in pool for side in range(2)}
    assert pool == {None} | {(i, n-i) for n in range(t+2) for i in range(n+1)}
    assert 2*len(pool) == 2 + (t+2)*(t+3)
    for side in range(2):
        assert len({press(x, side) for x in pool}) == len(pool)
        for x in pool:
            assert not view(press(x, side))[side]
            assert view(press(x, side))[1-side] == view(x)[1-side]
            assert press(press(x, side), 1-side) == press(press(x, 1-side), side)
    assert sum(view(x) == (False, False) for x in pool) == 1 + t*(t+1)//2
    if t == 2:
        assert len(pool) == 11
        assert view((1, 1)) == view(None)
        assert press((1, 1), 0) != press(None, 0)
