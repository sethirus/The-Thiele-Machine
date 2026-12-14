"""Check specific paths in the finite and all-time two-lever constructions."""
import pytest

from research.frame.check_levers import require_closed


def reached(start, buttons, t):
    places = set(start)
    for _ in range(t):
        places.update({f(x) for f in buttons for x in places})
    return places


def separate(places, f):
    return len({f(x) for x in places}) == len(places)


@pytest.mark.parametrize("t", range(1, 13))
@pytest.mark.parametrize("joint", (True, False))
@pytest.mark.parametrize("finite", (True, False))
def test_lifetimes(t, joint, finite):
    # Negative indices represent the A trail, positive indices the B trail.
    # Only -1 and 1 have a nonzero display.
    starts = {-1, 1, 2}

    def left(x):
        if x == 1:
            return x
        if joint:
            if x > 0 or (finite and x == -1-t):
                return x
            return x-1
        if x == -1:
            return 2
        return min(x+1, t+2) if finite else x+1

    def right(x):
        if x == -1 or (joint and x < 0):
            return x
        if joint and finite and x == t+1:
            return -1-t
        return min(x+1, t+2) if finite else x+1

    buttons = left, right
    before = reached(starts, buttons, t-1)
    final = reached(starts, buttons, t)
    assert len(final) == (2*t+3-int(finite) if joint else t+3)
    for f in buttons:
        assert separate(before, f)
        assert separate(final, f) == (not finite)
        if finite:
            assert {f(x) for x in final} <= final
    assert all(left(right(x)) == right(left(x)) for x in final) == joint
    for x in final:
        assert (left(x) in (-1, 1)) == (x == 1)
        assert (right(x) in (-1, 1)) == (x == -1)


def test_exact_report_count():
    names = ["idle_places_a", "idle_places_b"]
    line = "Closed under the global context\n"
    require_closed(names, 2*line)
    for out in (line, 3*line, line + "Axioms:\n" + line):
        with pytest.raises(ValueError, match="lever assumptions"):
            require_closed(names, out)
