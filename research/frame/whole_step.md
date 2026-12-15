# What depends on a lossless step?

P19 asks about two different complete starting states under **the same**
update. A left inverse settles that mathematical question. If their
finishes agree, apply the inverse to the common finish. This recovers
both starts, so they agree too. [WholeStep.v](WholeStep.v) checks the
argument and its limits.

* With a closed unitary evolution let U be the evolution and V its
  adjoint. The inverse on density matrices takes a matrix y to V y U.
  Substituting y = U x V and grouping the factors gives (V U) x (V U)
  = x. The proof only needs associativity, identity and V U = I.
  This says nothing about throwing away the environment or collapsing
  a state during measurement.
* In the motion example use positions **and velocities** on a common
  interval of existence. The local force bound holds uniformly for
  nearby times in each neighborhood. Two solutions that meet agree
  throughout that interval by the uniqueness proof in
  [ch20_newton.v](../../monograph/checks/ch20_newton.v). No claim of
  global existence is needed. The same file gives a meeting on the
  dome when the local bound fails.
* Swapping two bits preserves the pair. Looking at just the first bit
  after the swap loses the old first bit. Where the book demands that
  the whole step preserve it, two identical visible finishes must have
  different outside finishes. Drop that demand and the closing map in
  [Chapter 0](../../monograph/checks/ch00_free_alone.v) merges them.

## The four premises beside Chapter 3

The finite input list in the run count can be a subset of an infinite
space. Every image is at most as large as its source. Subtract successive
sizes and add them up. Intermediate sizes cancel. Neither one-to-one
motion nor a physical ceiling is needed. [Prices.v](Prices.v) proves
this as `telescope` and `drop`. Its `old_yes` also shows why a true bit
already present at the start cannot certify a new event.

The outside-room inference uses one-to-one motion of the whole. A finite
capacity assumption is needed to say a real region must run out. A
clean start is needed to infer a new event from a finished flag.
The heat inference requires its own bath and independence conditions.
For instance clearing a known bit removes no uncertainty. Counting
states alone supplies no temperature. The finite bath proofs are
checked separately by [the same replay](check_thermal.py).
The choice of reading and the tariff are conventions in the machine
definition. None of these arguments establishes a universal physical
law. WORLD, BATH and the source checks for the heat results remain separate.

## The common return test

Suppose one instruction makes a permanent false-to-true change in
a finite internal machine. By the kernel's permanent flip theorem,
two internal starts have the same internal finish under that instruction.
Lend each the same outside state. If every start could hand back the
same outside finish, those two full finishes would agree, contrary to
one-to-one motion of the whole. The returned value need not even be
the original loan for this contradiction. The rule must implement the
instruction on **all** internal starts. A promise covering only a
single known start would not give us the pair.
