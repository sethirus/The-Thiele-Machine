# Which 23-place machine?

Each layout redirects one arrow of the same cycle. In both machines
there are 22 open places numbered 0 through 21 and one shut place.
Every open place has a button. Pressing button i shuts place i and
moves each place on list i to i. Everything else stays put. Each
whole output can have two predecessors per button. All 23 places are
possible starts and the outside setting always starts at zero.

The open places each appear on two lists. Draw arrows to those two
list numbers. Follow the cycle one or two steps forward. In the
[book's machine](reserve.md) the arrow from 20 to 0 goes to 1
instead. In the [second machine](stationary.md#reaching-the-cutoff)
the arrow from 21 to 0 goes to 20 instead. The list for 0 therefore
receives 21 in the book and 20 in the second machine.

## Exact comparison under DESK-RESERVE

Use p+4 open places, so p=18 above. In the book use m=p+2.
[ReserveDesk.gap](../ReserveDesk.lean) gives three times its minimum
whole width as 20·2ᵖ + (−1)ᵖ. For the second layout
[TwoWheel.whole and size](../TwoWheel.lean) give 20·2ᵖ − 2(−1)ᵖ
for three times the minimum. Both quantify over a single wiring that
works at every deadline. Subtracting gives a difference of (−1)ᵖ
settings. The book needs 1,747,627 settings at 23 places and the
second machine needs 1,747,626. At the next size the order reverses.

TwoWheel.fractional proves that the second layout has minimum real
reserve exactly two. The integer construction divided by its smallest
entry attains two. The converse combines the four boundary inequalities
with the interior bounds on u(i) + 2u(i+1). Allowing fractions makes a
large difference even though changing the layout changes the integer
answer by just one. This comparison establishes no priority claim.

Run `python research/frame/check_two_wheel.py` for a fresh Lean replay.
Run `python -m pytest -q tests/test_two_wheel.py` to compare the incoming
lists with independently generated outgoing arrows, compute the widths
from rooted trees and check the actual wiring at small sizes.
