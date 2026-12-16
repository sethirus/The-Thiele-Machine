# Does zero bits per press mean the drawer will last?

One desk can keep using its first setting forever. Another needs a million
and one settings after a million presses. Both average zero additional bits
per press in the limit. A short table of integers can certify the difference
for every future press.

Take the second desk with two tickets. In order U, V, A, B its buttons
read ABAA and BABB. Try this table.

    now       2  2  1  1
    change    0  0  1  1
    next      0  0  0  0

At A the first button receives U, A and B. They contribute 4 initially,
exactly twice the next entry at A. Their changes sum to 2, exactly twice
the change at A. At B the second button does the same. The other button
has just one predecessor at each of A and B. The two outside entries can
always be retained. So every row of $(2,2,t+1,t+1)$ pays for the next,
and at every place one choice fills the proposed bill exactly. We started
with at most twice as much as the real desk. Its true width is therefore
between $(t+1)/2$ and $\max(2,t+1)$ for every $t$. That proves the degree.
The separate calculation in Chapter 21 gives the exact width $t+1$.

## A certificate for any degree

Give an integer base $b\ge1$, degree $d$, and nonnegative integer vectors
$C_0,\ldots,C_d$ with $C_d$ nonzero. Write $C_{d+1}=0$.
The proposed vector after $t$ presses is

$$p_t=b^t\sum_{j=0}^d \binom{t}{j} C_j.$$

Write $N_j=b(C_j+C_{j+1})$. Pascal's identity says the same formula
with $N$ instead of $C$ gives $p_{t+1}$. Make these finite checks.

1. The actual start vector is at most $C_0$, and $C_0$ is at most
   $Lr_h$ for positive integer $L$ and finite delay $h$. This keeps
   unreachable states from supplying a spurious lower bound.
2. At each destination $y$ and for every $j$, require
   $C_j(y)\le N_j(y)$ and, for **every** button $a$,
   $\sum_{f_a(x)=y} C_j(x)\le k_a N_j(y)$.
3. For each destination choose one option, either retention or one
   button, giving equality for **all** columns there.

Multiply these inequalities by the nonnegative binomial weights and
add. The integer $p_{t+1}$ covers every choice at $p_t$, even after
rounding up. One option per destination attains equality before
rounding. By induction $r_t\le p_t\le Lr_{t+h}$. For the second
inequality use the attaining row and the fact that each actual step
covers every incoming sum. No stationary choice is imposed on the
actual machine.

Let $A$ be the largest sum of coefficients at any one place. Then
$W_t\le A b^t(t+1)^d$ since $\binom{t}{j}\le(t+1)^d$ for $j\le d$.
Conversely $b^t(t+1)^d\le d!\,L W_{t+d+h}$ by the nonzero last vector
and $d!\binom{t+d}{d}\ge(t+1)^d$. A fixed shift changes the comparison
by at most a constant factor. This certifies the order
$\Theta(b^t(t+1)^d)$, including the case $b=1$.

## Why a certificate should exist at the critical rate

This part uses the unformalized [growth proof](review.tex), pages 3–5.
When the spectral base is one, all reachable coordinates have poles because
retention is allowed. The extracted vector $h(t)$ consists of rational
polynomials positive for large $t$, of maximum degree $m-1$. For one
fixed selection of rows $P$, $h(t+1)=Ph(t)=H(h(t))$ for all large $t$.

Shift by an integer $s$ and expand in the binomial basis. The coefficients
are forward differences at $s$. Every nonzero polynomial among the
coordinates and all the row slacks has positive leading coefficient.
The same holds for every nonzero forward difference, so one sufficiently
large shift makes all their coefficients nonnegative. The maximizing
rows still have zero slack. Clear denominators by one common multiplier,
extend by zero on unreachable states and use a delay long enough to reach
all accessible places. These are precisely checks 1–3 above. Consequently
the draft predicts certificates of degree at most the number of reachable
places minus one at base one. The formal soundness proof needs none
of that existence argument. Failure to find a certificate proves nothing
about the degree.

## Reproduce a search

From the repository root run this with SymPy installed.

```python
from research.frame.button_room import example
from research.frame.growth.certificate import discover, verify

desk = example(True, 2)
columns = discover(desk)
if columns is not None:
    print(columns, verify(desk, columns))
```

Discovery tries rational discounted policies near one and up to 64
shifts. The independent integer check returns the degree, delay and
factor. The checker accepts a supplied integer base. Discovery targets
base one only. The Lean proof checks the general implication and a
three-place quadratic instance directly. It does not run the Python
search or assume that its outputs are valid.
