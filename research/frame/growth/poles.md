# Finding both numbers from the buttons

The proof of [the growth order](rate.md) starts from a fixed policy
arbitrarily close to the threshold. The [calculator](poles.py) instead
tries all undominated choices, so it is for small machines. It needs
Python and SymPy. From the repository root try the following.

```python
from research.frame.button_room import Desk
from research.frame.growth.poles import growth

m = Desk(4, frozenset(range(4)),
         ((0,0,2,3), (1,1,2,3), (2,)*4, (3,)*4), (1,)*4)
print(growth(m))  # (2, 1)
```

The two numbers are the exponential base and the power of time. Here
the two pairs start at one. The first pair doubles. The second pair
gets twice its own old value and twice the first pair's old value.
Dividing by the doubling factor leaves an increase of one each time.
The answer is exactly $(t+1)2^t$. The general guarantee is up to
constant factors.

## Why the calculation works

Discard unreachable places. Drop a row if another row at the same
destination dominates it entry by entry and differs somewhere. The
maximum on every nonnegative vector stays the same, including the
rounded integer iteration. This deletion can leave several tied choices.

Start by grouping places with the same initial count. Add the
coefficients within each group in each row, discard dominated sums
and split any group whose places now have different lists. Each
proper split increases the number of groups and the numbering settles
in order of first appearance. At stability, copying each group's count
to all its members commutes with taking maximum offers and rounding.
Induction therefore preserves the whole sequence and its maximum.
Enumerate all products of the remaining lists of group rows. The
argument in the note works for these nonnegative rows too. Retention
is still available in the maximum even if some other row dominates it.
For the positive-root argument one can always choose rows at least
as large as the identity, hence a matrix of spectral radius at least one.

Fix one resulting matrix $P$. Form the columns $v_j=P^j\mathbf 1$
starting with all ones. Use rational elimination to find the first
dependence
$ v_m=\sum_{j<m} c_j v_j $.
The first $m$ columns are independent, so
$q(b)=b^m-\sum_{j<m} c_j b^j$ is the monic polynomial of least degree
with $q(P)\mathbf 1=0$. The code checks the relation after elimination.

This polynomial is the least common denominator, made monic, of the
entries in $(bI-P)^{-1}\mathbf 1$. Indeed, polynomial division gives
$q(b)I-q(P)=(bI-P)A(b)$ for a polynomial matrix $A$. Conversely if
$h(b)\mathbf 1=(bI-P)w(b)$ with polynomial $w$, replace each column
coefficient $b^j w_j$ by $P^j w_j$ and add. The right side cancels.
Thus $h(P)\mathbf 1=0$ and division by $q$ leaves zero remainder.

Take the least common multiple over the choices. A nonzero pole of
$(I-zP)^{-1}\mathbf 1$ in the [research note](review.tex) has the
same order at $b=1/z$, since the two vectors differ by a factor
of $b$. The note's largest positive base is therefore the greatest
real root of this common polynomial. Its multiplicity minus one
is the degree by [the pole theorem](../../../monograph/desk_pole.tex). Taking a product in place of the least
common multiple would wrongly add orders from different policies.
For example, an identity matrix of any positive dimension gives
$q(b)=b-1$.

## Cross-check and limits

Run `python research/frame/growth/check.py .`. The original enumeration
uses every row, computes determinants and adjugates and checks orders
of vanishing at the supplied root. The new calculation starts with
the desk alone, removes dominated rows and uses column dependencies.
The replay compares the two for the eleven note examples and all
192 two-button two-place desks with ticket counts one or two and
nonempty starts. It also checks retention alone and twelve chains of
groups at bases 1, 2 and 3/2. Both calculations rely on SymPy for
exact algebra.

The order theorem in Lean does not assume these programs are correct.
[DeskPole.rule](../DeskPole.lean) checks the pole theorem separately.
It uses a quotient of polynomials on the original reachable states.
The Python code, grouping and polynomial elimination are outside Lean.
No historical priority is asserted.

## What the formal proof compares

[DeskShape.shape](../DeskShape.lean) supplies a single degree d for the
rounded width and the column equations. At zero rate the integer array
covers the whole column after n steps. This permits R zero there. At
positive rate the spare column R comes from the extra coefficient.

[DeskResolvent.source](../DeskResolvent.lean) constructs the rational
response to a column of ones on reachable places from the adjugate and
characteristic polynomial. Retention with forcing zero on all unreachable
places gives zero there for b above the boundary. Each real table is
represented on the live places. The comparison lemma uses the largest
ratio of a difference to a strictly passing sheet. It checks one
arbitrary table at a time and makes no assumptions about the sequence
of winning rows in the rounded recurrence.

[DeskSeries.weighted](../DeskSeries.lean) proves the cancellation for
the finite weighted sum of the columns. [DeskPole.Order](../DeskPole.lean)
bounds every absolute response after multiplication by $(b-a)^{d+1}$
on approach to the maximum base a from above. A single fixed table
and coordinate stay bounded away from zero after the same multiplication.
DeskPole.unique checks uniqueness of this exponent. For rational
functions this is the largest pole order. Factor numerator and
denominator into powers of b−a times polynomials nonzero at a. The
remaining quotient approaches a finite nonzero limit. A zero numerator
contributes no pole. In the note the variable is reciprocal, with
$1/b-1/a=(a-b)/(ab)$ and a positive boundary, so this substitution
preserves pole orders.
