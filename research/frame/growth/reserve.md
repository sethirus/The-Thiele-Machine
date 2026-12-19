# A drawer that fits on paper

Claim 92g asks whether **some** finite wheel lasts forever. A different
question is whether the wheel you already own will do. Fractions can be
dangerous in that question. Here is a family where three settings pass
every fractional check, while the actual wheel needs exponentially many.

## First try the wheel you own

For $n$ inside places, $d$ allowed starts and $W$ settings, test through
$H=nW-d+1$ presses with the original rule of 92d. If the wheel passes,
the very same wiring works forever. Start with the $d$ allowed places
and a blank wheel. Keep every whole state reached in at most $t$ presses.
Each strict increase adds at least one member. There are only $nW$ possible
members. Before the deadline some step therefore adds none. All further
presses stay in that set since each instruction is fixed. Its outgoing
arrows have already been tested. This proves both directions of the
[fixed wheel test](../FixedWheel.lean) by 92d. The count-only calculator
can stop earlier on the first repeated row or overflow.

## How large can the error from using fractions get?

Choose $m\ge2$. Make $m+2$ open places numbered $0$ through $m+1$ and
one shut place. Every place is an allowed start. Give every button two
tickets and price it at one. For each open place $i$ provide one button.
It shuts $i$, sends the places on the following list to $i$, and leaves
all others unchanged, including the shut place.

| Button | Arrivals at the vacated place |
| --- | --- |
| 0 | $m+1$ |
| 1 | $0,m,m+1$ |
| $i=2,\ldots,m+1$ | $i-2,i-1$ |

These are Thiele machines. The reading says whether the place is shut.
It never falls, and any open start can raise it in one press.

Let $u_i$ count settings reserved at $i$. The shut place needs at least
$\max_i u_i$, which also suffices there. At every open place the only
substantial test is that its listed arrivals sum to at most $2u_i$.
Every open place appears twice in the lists. Add all the inequalities.
The two sums agree, so every inequality is tight.

Write $a=u_0$ and $D=u_1-u_0$. Then $u_{m+1}=2a$. From place 2 onward
each entry is the average of the two before it. Successive differences
are therefore $D,-D/2,D/4,\ldots,(-1)^mD/2^m$. In particular $D>0$
since the last entry exceeds the first. The quantity $u_i+2u_{i+1}$
is constant. Comparing its first and last values gives

$$3a+2D=6a-(-1)^m D/2^m.$$

With integers, the last difference forces $D$ to be a positive multiple
of $2^m$. Take the smallest choice. It gives

$$a=\frac{2^{m+1}+(-1)^m}{3},\qquad
  W_{\min}=u_1=\frac{5\cdot 2^m+(-1)^m}{3}.$$

Here $a$ is integral since $2\equiv-1$ modulo three. Start with
$a,a+2^m$ and take the successive averages. The displayed differences
are all integers. The invariant and the last difference give
$u_{m+1}=2a$, so button 0 fits. Button 1 now fits by the sum of all
rows. Every average stays between the first two entries. Put the maximum
at shut and apply the fixed wiring construction to this invariant reserve.
Conversely a finite wheel working forever supplies an integer reserve
within its size by counting reachable settings. This proves minimality.

With fractions, divide all these entries by $a$. Every start still has
weight at least one and the largest weight is $1+2^m/a\le3$.
Thus the gap is exponential even with just two tickets and the same
two-valued reading throughout. The gap concerns the number of settings.
The extra cost in bits is linear in $m$.

| Total places | Fractional budget that passes | Least integer settings |
| ---: | ---: | ---: |
| 5 | 3 | 7 |
| 6 | 3 | 13 |
| 7 | 3 | 27 |
| 11 | 3 | 427 |
| 23 | 3 | 1,747,627 |

This compares a fractional relaxation to a worst-case exact implementation.
It makes no claim about physical heat or publication priority.

## Try the wiring

The [book and specification](../../../monograph/desk_reserve.tex)
share the proof. [Lean](../ReserveDesk.lean) connects the button map
to the actual wiring predicate and the real reserve inequalities.
It uses reals for fractions and supplies the ratio of two whole
numbers as a witness. [Coq](../ReserveButtons.v) checks the reading,
price and rise on the corresponding state table. The following
Python implementation illustrates a choice of wiring.

From the root of the repository, try the following in Python.

```python
from research.frame.growth.reserve import Wheel
wheel = Wheel(20)
state = (21, 0)
history = []
for button in (1, 2, 3, 4, 4):
    state, ticket = wheel.press(button, state)
    history.append((button, ticket))
    print(button, state, ticket)
for button, ticket in reversed(history):
    state = wheel.undo(button, state, ticket)
assert state == (21, 0)
```

The last press ends at shut with setting 1,267,029. Ticket one
says we came from place 4. Ticket zero could have given the same
finish from shut. The history here belongs to the person undoing
the run. The next press only sees the label and setting.

The numbered inputs on each arrival list are laid end to end.
Divide the position by two. The quotient is the new setting and
the remainder is the ticket. Every position is used since the
arrival sum is tight. At shut, ticket zero keeps an existing
setting and ticket one brings one in from the vacated place.
Each inactive setting outside the reserve passes through unchanged
with ticket zero. These inputs can never occur from the blank.
The tests exhaust all whole states and both ticket values on each
button for m from 2 through 7, including unused outputs. They also
exercise interval boundaries and the example above for m = 20.

## Priority

[The comparison with rooted tree counts](stationary.md) gives the exact
ratio for this family and a second family at the fractional cutoff of
two. It checks the probability and integer conventions separately.

The open-place equalities have another reading. From each open
place, give probability one half to each of the two lists that
contain it. After normalizing the open counts by their sum, the
equalities are precisely stationarity for this walk. Conversely
scaling any strictly positive stationary vector to minimum entry
one gives feasible real weights with shut set to the maximum.
This suggests checking bounds on the smallest integer stationary
vector of a directed graph with two edges leaving each vertex,
including the Markov chain tree theorem and period vectors in
rotor routing. Distinguish a large denominator after normalizing
the sum to one from a large ratio between the least integer and
fractional maxima under the start constraints.
[The comparison with prior statements](prior/README.md) identifies the
whole reserve with the primitive period vector of Björner and Lovász
(1992, Proposition 4.1). The cutoff at two and the two families were
not found. No priority claim is made here.
