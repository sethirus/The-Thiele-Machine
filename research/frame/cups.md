# What happened before the cup went up?

Try two moves, STAMP and WAIT, at the very same place. One turns up
the cup. The other leaves it down. Watching just the place misses the
difference. That is why [the proof](MoveCups.v) lets an event read the
instruction too. It also lets the machine have extra hidden state.

For each place and instruction, ask what the rule would do to a down
cup. That gives an event. On an up cup permanence fixes the result.
Those two cases cover every step. Induction gives the original position
of the cup OR the occurrence of the event anywhere along the run. An
up cup proves an occurrence only when we started down. Conversely, if
a run encounters the event, take its first occurrence. That supplies
the required rise even if the occurrence originally exhibited came later.

The replay uses the five rules in the mathematical specification.
It covers the clean start, the toggle, the hidden clock (even when the
clock matches the visible position on every reachable state), and the
strip of old positions. Equality of two new strips recovers the last
position and the old strip. Injectivity downstairs recovers the rest.
Length rules out a return. The finite converse uses the permanent
record proof in RecordAxisDiscrimination.

Adding one to each charge leaves the cup unchanged. The extra tally
starts at zero and increases by the old difference plus one. Dropping
it recovers the old run by induction. Choosing two different events can
instead change the cup even on the same move. With the die, after a
one, the one cup is up and the six cup reports exactly whether a six
has occurred since. The coin example uses integer weights. Both boxes
allow either outcome from down, with the same price per outcome.
Normalizing gives one half and two thirds. Neither can be a deterministic
function of the flag alone. If the coin toss is supplied as an input,
the deterministic cup can read that input.

Run `python3 research/frame/check_cups.py`. The replay compiles copied
sources in a new directory, inspects every assumption report, runs
coqchk, then checks the chapter examples. These results concern the
record and its prices. A true record of a check still says nothing
about whether the checker itself is sound.
