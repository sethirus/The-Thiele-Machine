# The Thiele Machine

The Thiele Machine is the machine with the price in it, and it is the general thing. The computer is what's left of it when you cover its record and set the price of settling to zero. The price sits in the step where something settles and stays settled. It can be built up from a single point.

This repository holds the exact statements, a formal development that checks them, the tooling and tests that keep that development honest, the record of the earlier builds, and the defensive publication that keeps all of it free to use.

[Exact statements](monograph/thiele_machine_math_spec.pdf) · [Plain-text introduction](THIELE_MACHINE.txt) · [Formal development](coq/README.md) · [Reproduction](docs/REPRODUCTION.md)

## What it shows

The results below are stated with their conditions in the exact statements, and the [proof map](monograph/checks/proof_map.md) says of each claim whether it is shown, chosen, assumed, cited, a thesis or a belief.

- **Settling costs.** On a finite machine, a reading that stays can be raised only by a step where two states become one, or by never repeating a state. Put a price on the first and the toll follows.
- **Reading your own box has four prices.** A machine that skips work it has already paid for pays in fresh editions, a box that comes down, room for every value checked, or wrong answers. Under two stated conditions there is no fifth.
- **One machine can stand on another's settled box.** The pair is again a Thiele machine, the box below stays up, and a tower pays at least one at every level. Put together in a line and side by side, machines obey the laws you would hope for but one, which holds one way only, and where it gives is shown.
- **A closed quantum memory under dephasing has a linear ceiling.** n quantum bits keep one, close to perfectly, for at most about (1 - 2p)² (n + 1) / 4p(1 - p) ticks, where the ceiling in the paper that asked was about n cubed. Read the other way it is a rate: a machine that is handed blank quantum bits, or wipes its own, uses at least 4p(1 - p)·T / (1 - 2p)² of them, less its n + 1, to keep the bit perfectly for T ticks. It is proved in the exact statements from standard facts about entropy named there, with its counting steps checked in Coq, and the linear ceiling was not found in print.
- **Exact counts of the room it takes to hold off a merge.**
- **In the pebble game, the toll is the third axis of the time and space trade-off.** Play a chain of N dependent steps with S registers, each holding one whole answer or nothing: an answer goes on or comes off only beside the one before it, or is thrown away for a merge. S pennies on a strip reach exactly 2^S - 1 + M·2^(S-2) squares with M merges, so such a play costs at least ⌈(N - 2^S + 1) / 2^(S-2)⌉ merges however it is scheduled; at Turing's pace of two ticks a step the wall is exactly S(S+1)/2 + (S-1)M, one merge every S - 1 steps. The merge-free walls are Bennett's and Li, Tromp and Vitányi's; the price of a merge at each wall is new, and both walls are proved in Coq for every S of two or more and every M ([`ch22_toll.v`](monograph/checks/ch22_toll.v)). Between the walls the fewest ticks are known exactly for every S, M and N: a recipe of smaller runs, proved in Coq to be playable and unbeatable, which works out to a price list, one price a square, whose length is the first wall and whose count of prices up to 2 is the second, all of that proved in Coq too. All of it holds along any dependency path of any play. These are walls of the game and not of every machine. A machine that adds a new answer into a register already holding another, so that the register holds the two mixed, reaches square 5 with two registers and one merge, where the game stops at 4; that play is proved in Coq ([`ch22_xor.v`](monograph/checks/ch22_xor.v)). A play written out for every number of registers gets such a machine to the game's wall for one more merge than it paid; that play is proved in Coq as well, for every number of registers from two up and every number of merges ([`ch22_mixexact.v`](monograph/checks/ch22_mixexact.v)). With no merges such a machine gets no further than the game, for any number of registers: every play of it can be rewritten as a play of the game with the mixing laid over it. That proof is written out in [the exact statements](monograph/thiele_machine_math_spec.pdf) and its rewriting is run and refereed by machine ([`ch22_mixwall.py`](monograph/checks/ch22_mixwall.py)); the rewriting is not in Coq, but the wall it gives is, for every number of registers, by the other proof below. With merges, the game's wall for one more merge is exactly as far as it gets, 2^S − 1 + (M + 1)·2^(S−2), for every number of registers from two up and every number of merges from one up. That nothing gets past that wall is proved in Coq too, in the same file, so the wall is exact in Coq for every number of registers from two up and every number of merges. The proof reads a board as everything its registers can be added up to make, walks it from the far end the way the game's boards are walked, and counts merges from the start; it is written out in the exact statements too, and every lemma of it is checked by machine on all small boards and on every board reached with two and three registers ([`ch22_mixexact.py`](monograph/checks/ch22_mixexact.py)). Exhaustive search had found the same wall for two, three and four registers, and a shorter argument gives a ceiling four times as generous ([`ch22_mixmarks.py`](monograph/checks/ch22_mixmarks.py)). Against the clock there are searches only: with no merges, a machine that does nothing but add answers into registers is tick for tick no faster than the game for two, three and four registers ([`ch22_mixclock.py`](monograph/checks/ch22_mixclock.py)). A step that can be undone from its answer alone, like a counter, needs none of this. Off the chain the game is played on trees and tables too: two ticks a node is the floor on every graph (Coq), a tree of height h takes h + 2 pennies with merges to burn and at most one more with none (the second is Královič's and Chan, Lauria, Nordström and Vinyals's formula), so on a tree a merge buys almost no room and what it buys is time, and with merges to burn the least room and the fastest pace come together. The tree's floor of h + 2 is proved in Coq for every height. That last penny of room costs about a merge a level, exactly h - 5 merges from height six to 35. With no merges at all a tree is still done in its least room in about 3^h ticks, a fixed power of its size, which answers a question Komarath, Sarma and Sawlani listed as open in 2016; the play is proved in Coq for every height up to 133 and refereed move by move in code. The fewest ticks in between are found by search ([`ch22_wide.py`](monograph/checks/ch22_wide.py)). And some of the toll comes from the function: nothing for a Fourier transform done in place in exact arithmetic, one bit a butterfly in integers that wrap, between nothing and the whole smaller operand in floats, log2(N!) merges for any sorting network.
- **What a run computes is what it settles.** Ask any yes-or-no question about where a machine is. Its answer is kept from a place when every later look agrees. A run leaves something kept that was open at its start exactly when no run leads from where it ends back to where it began, and every record read off the machine that never comes down rises only on such a run. By Turing's definition of 1936, by the stopping definition and by Putnam's and Gold's limit definition, a machine computes an answer exactly when a named question turns to yes and is kept. So with "computes" meaning what a run comes to keep, which is a chosen meaning and labeled as one, a machine that computes anything is a Thiele machine once the moves with no way back are priced, and meets every line but the toll at no price. On finitely many states with no two arrows meeting nothing is computed. Proved in Coq for any machine with any moves ([`ch23_what_a_run_computes.v`](monograph/checks/ch23_what_a_run_computes.v)) and tried on every small machine.
- **An engine that runs this way.** In [`tower/`](tower/README.md), finished work shuts into a point with a receipt, nothing above moves until it has, and a move may keep a bucket if a guard confirms it. Run on this repository's own checks with `make tower`, it gives the same verdict as the test suite, and after a change to the comments of a proof file it does not recompile it, where a check keyed by the file's exact text does.

The proofs carry no axioms of their own. Where a check uses Coq's standard real numbers, the proof map says so.

## The picture

Start inside a point. A point has one place in it, so there's nothing about it to be one way or another but one question: is the point there? Open, the question is unanswered, and a point can't be told from nothing. Answered, it's shut, as the point or as not the point, and a shut that could come undone never settled anything, so shut stays shut the way it shut. Three ways to be, and the only move a point has is onto itself.

Draw it on the back of your hand. Three dots, for open, shut as the point and shut as not the point. From open, an arrow to each shut dot; from each shut dot, going in again curls an arrow back into itself. Follow one move with your finger: from open it lands on shut, and from shut it lands on shut again. Two arrows, one landing place, and however you draw it, as long as shut stays shut the way it shut, two arrows meet. Standing on that dot, there's nothing to say whether it just shut or was shut all along.

Every Thiele machine, read through the right yes-or-no question, carries that shape at a bigger size. Out on a line, it's a computer you can run with a pencil. Write 3 on a scrap of paper. The move is: erase the number and write the next one up. Tell it to stop at 5, and ask one question of each number: is it done? 3, no. 4, no. 5, yes. Once it says yes it keeps saying yes, because the machine has stopped.

A machine that has stopped is still somewhere on the next tick. 5 goes to 5. Draw the arrows: 4 goes to 5, and 5 goes to 5. Two different starting places, one landing place. Standing on 5, you can't tell whether you just got there or have been there all along.

Try to dodge it. Let the stopped machine rock between 5-tick and 5-tock, both saying done. Now 4 goes to 5-tick and 5-tock goes to 5-tick: two arrows still land on one spot. The one way out is to never land anywhere twice, writing something new on every tick, and on a finite sheet the paper runs out.

So whenever a machine settles an answer and keeps it, two states become one, or it uses up fresh paper on every tick for as long as it runs. That part isn't a choice. You drew it, and it's proved for any machine that goes from one state to a next. What I do with it is a choice, and I say so: I charge for the move where the answer goes from not done to done.

## The definition

A thing. Moves that take it to the next thing. A way to tell how settled the thing is, where settled never goes back to unsettled. Some run, from a start you pick, that actually settles it more than it was. A price on every move, nothing or more, never a refund. And one rule, the toll: a move that settles something more than it was costs something.

Settled can be yes or no, or a checklist of ticks that don't come off. When something other than the machine picks what happens next, chance or a person or a message coming in, each way it can go is its own move, and the picking sits outside the machine.

Read the way people read it now, with a stop in it, Turing's machine already has something that settles and stays settled: whether it has stopped. What it doesn't have is a price on the move that stops it. Put one in and a Turing machine that ever stops fits the definition. His own 1936 machines weren't built to stop. They kept something else for good, the digits of their answer, by how he wrote his tables, and that was free too. Cover a Thiele machine's record and set the price of settling to zero, and what's left is a bare machine that steps: every one of them, Turing's included, is a Thiele machine with a blindfold on.

One more condition does a lot of work, and it's one you put on a machine, not part of the definition. A record is **established** when it goes up only right after a passing check of the very claim it records, with nothing that claim is about changed in between. Two computers can end with the same sorted list, one checked and one copied. A ticked box that only goes up after the check tells them apart.

## What's in this repository

### The statements and their checks

- [The exact statements](monograph/thiele_machine_math_spec.pdf): each definition and each result, with its hypotheses written out.
- [The checks](monograph/checks/): a Python check for every result that counts something, trying every small case, and short formal proofs of the newer results. The [proof map](monograph/checks/proof_map.md) lists every claim with its kind, the check that tests it and the proofs that cover it.
- [`THIELE_MACHINE.txt`](THIELE_MACHINE.txt), the short version in plain text.

### The formal development

- [`coq/`](coq/README.md): the model and its results in Coq 8.18. [`coq/kernel/`](coq/kernel/README.md) holds the definition over any order and the member predicate (`foundation/`), the toll and its consequences on finite machines with their log, entropy and heat forms (`nfi/`), windows and the pointer criterion (`frontier/`), narrow models of external systems such as Certificate Transparency, proof-carrying code, TPM quotes, Casper FFG and gas metering (`reductions/`), and a two-state calorimeter protocol (`thermodynamic/`). [`coq/RESULTS.md`](coq/RESULTS.md) lists what the formal check covers and its status.
- [`minimal/`](minimal/): the small models on the Coq standard library alone, among them the smallest machine, the step law, merge or fresh states, recurrence, the noisy and quantum forms, and the verifier collision.

The arguments are written out to be followed by hand; the formal development is a tool for catching mistakes in them, not a reason to believe them. It's held to its own gates: every proof builds with nothing admitted, no theorem depends on a project-local axiom, the assumption receipt (`artifacts/print_assumptions_all_proofs.json`) records the axioms every named declaration uses, a vacuity gate checks that the headline theorems aren't true for an empty reason, the Inquisitor audits proof hygiene, and `coqchk` rechecks every module.

### Tooling and tests

- [`scripts/`](scripts/): the build and audit tooling, among them `reproduce_coq.py` (a fresh source-only rebuild), the receipt and vacuity scripts, the Inquisitor, `break_it.py` (a search of every small machine for counterexamples to the counting results, with a control for each premise) and `bead_erasure_sim.py` (a simulation of a bead-erasure model, not a measurement).
- [`tower/`](tower/README.md): the engine and this repository's checks run on it (`make tower`).
- [`tests/`](tests/): the pytest suite, which runs the checks, the searches, the document checks and the formal gates.
- [`docs/`](docs/): how to reproduce everything ([`REPRODUCTION.md`](docs/REPRODUCTION.md)), what counts as proved, tested or simulated ([`ASSURANCE.md`](docs/ASSURANCE.md)), and which generated files are kept ([`ARTIFACTS.md`](docs/ARTIFACTS.md)).

```sh
make verify        # compile the axiom-free core in minimal/ and run the clean-room measurement
make coq-gate      # build every proof and fail on any Admitted
make test          # run the test suite
```

### Earlier builds

The model has been built more than once, and each build is kept where it can be checked:

- Release v3.3.0 carried a 51-instruction virtual machine, an extracted OCaml runner, a Kami CPU, generated Verilog and an FPGA bitstream, all proved to obey the toll.
- Release v4.1.1 carried a small two-counter machine whose record goes up only after a checked, committed and certified claim, its universal programs, a verified compiler, and the CHSH and Tsirelson mathematics.
- [`archive/`](archive/README.md) keeps the sources set aside from the main tree. None of it is built or tested with the main tree; check out the tag it names to run it.

### Defensive publication

[`TECHNICAL_DISCLOSURE.md`](TECHNICAL_DISCLOSURE.md) records every concept in this repository with its dates and locations, so no one can claim it as new. The [patent pledge](PATENT_PLEDGE.md) is my commitment not to sue anyone for patent infringement over using, building or describing any of it, unless they sue first.

## The results one at a time

Each of these holds under the conditions stated with it.

- **The point.** A point has one place and one question, whether it's there, and answering it shuts the point for good, with two arrows landing on the shut dot however its moves are drawn. Where a road can just vanish, the way it does for a machine drawn by itself, that's the whole story. Where nothing is ever lost, which is how physics usually writes the laws underneath, a point can't shut on only so much room. With room that never runs out it can, for one bit when nothing already holds its road and a new place every tick, and a point alone has that room if it keeps what it closes over when it goes in. Priced at 1 on going in, the point is a Thiele machine, and every Thiele machine, read through the right yes-or-no question about how settled it is, has the point's move in it.
- **Keeping takes a merge or fresh paper.** Every step of a machine with one next state lands somewhere new, makes two arrows meet, or goes round a loop. On finitely many states, settling something for good makes two arrows meet.
- **The toll isn't only a preference.** With finitely many states, settled staying settled, and Bennett's rule (a move where two arrows meet costs at least one), the toll follows. Take any one of the three away and a machine walks through.
- **The smallest one.** Two boxes and one move that sends both to YES: the point asked only whether it's shut. Every machine with a move is what's left of a Thiele machine once you cover a coin.
- **Looking isn't keeping.** A look can be free; it uses a blank page that can be handed back. Keeping what you saw is what pays.
- **A window can't price what it hides.** A window with a clash can't price exactly, and there is a least it has to overcharge.
- **A box over any machine.** A box that answers only to the machine and never comes down is a cup turned by one event.
- **Four doors.** A machine that reads its box to skip work it already paid for pays in fresh editions, a box that comes down, room for every value checked, or wrong answers, and under two stated conditions there's no fifth.
- **The next level.** Stand one Thiele machine on another, the upper one's moves taking effect only while a yes-or-no reading of the lower record says yes, a reading its climbing can turn to yes and never back. The two together are a Thiele machine. Once the reading says yes it says yes after every move, the upper machine moves only from a state where it already does, and a move made too early changes nothing and is still charged. The toll carries up: from a start where the lower reading says no, raising the upper record costs at least two, and a tower pays at least one at every level.
- **What a machine can't decide about itself.** No procedure inside the machine decides whether its own shortcuts are sound, under the conditions stated.
- **Heat, given something warm.** Grant three conditions: nothing is lost, or at least the even spread is kept, the surroundings are a heat bath at a temperature above zero, and the bath starts apart from the machine, with whatever runs the step apart from the two together and back where it began. Then a merge of states the machine could really have been in gives off at least kT ln 2 of heat for every bit it removes, on average. That's David Reeb and Michael Wolf's theorem, and it's Landauer's principle with its conditions written out. The principle has its critics. On a state that's already known there's no floor.
- **How much room keeping takes.** Exact counts of the states a machine needs to hold off a merge.
- **A quantum memory with no fresh paper.** A closed quantum memory of n quantum bits under dephasing at chance p, with no fresh bits and nothing measured and fed back, keeps one quantum bit close to perfectly for at most about (1 - 2p) squared times (n + 1) over 4p(1 - p) ticks, where the ceiling in the paper that asked was about n cubed. Read the other way, a machine that is handed blank quantum bits, or wipes its own, uses at least 4p(1 - p) times T over (1 - 2p) squared of them, less its n + 1, to keep the bit perfectly for T ticks.
- **The inside as a space.** Lay out the histories of a record whose places each have a longest climb above them. A history stands alone, with some stretch from its start that no other history shares, exactly when it reaches a place with nothing above it. Take away the ones that stand alone, round after round, and after k rounds what's left is exactly the histories that at every tick have at least k steps left to climb. A history at a place with steps left to climb has a different history that agrees with it so far, so no finite stretch tells it from one that moves on the next tick.
- **What a run computes.** A step settles something that was open exactly when there's no way back from where it lands to where it left. The record of what's kept is fixed by the machine's own steps, never goes back, and sits under every record that stays. Turing's figures, a machine that stops with its answer showing, and a guess that finally stays put are each a box that goes up and stays up. With that as the meaning of the word, settling is what computing is.
- **In a line and side by side.** Read as up when both are, standing one machine on another gives the same machine whichever two of three are joined first, and a machine with one state and no moves changes nothing under one, on one or beside one. Side by side, read the same way, is the same machine either way round and grouped either way. Standing on is not: a cup on a machine that never says yes is not that machine on a cup. Two stacks side by side take every step a pair standing on a pair takes, or the step was held back, and once both lower machines read yes the two agree step for step.

The theses are labeled as theses, among them the pointer thesis and the Thiele thesis. That settling is what computing is, and the computers we build are its shadow, is shown with one meaning chosen and labeled as chosen: what a run computes is what it comes to keep that it didn't keep at its start. The Thiele thesis is that nothing in the world crowds itself: take anything physical together with everything it touches, spread the chances evenly over its states, and every step leaves them spread evenly. Grant it, and keeping an answer for good, on finitely many states, takes room outside whatever holds the answer. When that room comes from a heat bath that meets the other two conditions of the heat floor above, it costs heat; that floor needs only steps that keep the even spread, which the thesis grants.

## Publication and license

Devon Thiele (2026). To cite this repository, use [`CITATION.cff`](CITATION.cff).
[Publication record](https://doi.org/10.5281/zenodo.17316437) · [Tagged releases](https://github.com/sethirus/The-Thiele-Machine/releases)

Each version of the publication record carries the matching tagged snapshot of this repository.

The software is licensed under [Apache 2.0](LICENSE). The written documents, the exact statements and `THIELE_MACHINE.txt` among them, are licensed under CC-BY-SA-4.0.

Questions, objections and corrections: thethielemachine@gmail.com, or [open an issue](https://github.com/sethirus/The-Thiele-Machine/issues).
