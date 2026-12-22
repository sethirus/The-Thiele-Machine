# The Thiele Machine

Wipe one square of tape. It could have been blank, or it could have held a mark. Both trials finish with the same blank square. Suppose the complete machine has to keep the two starts distinguishable. Where did the difference go? Give it a spare blank square and swap the two squares. Look under the spare and you can tell. Cover it and you see exactly the wipe the tape instruction promised.

The Thiele Machine starts with the whole move. Which answers can still change? Which ones will every allowed next move preserve? It puts a price on an instruction that can make a new answer stay. In the ordinary tape description the spare and its refill bill drop out of view. Both trials can have the same tape and tick count. Keeping their old difference somewhere takes room; choosing the unit on the price card is a separate step.

Can a Turing machine keep track of the spare square too? Give the clerk its starting contents and effective rules for both squares, and it can reproduce every requested step. Give it only the wiped square, and the old mark is gone from that description. Two states can share a name whenever every permitted sequence of buttons gives the same replies. [Finite-trial representation, Claim 117j](monograph/representing_a_run.tex)

This repository holds the exact statements, a formal development that checks them, the tooling and tests that keep that development honest, the record of the earlier builds, and the defensive publication that keeps all of it free to use.

[Read The Thiele Machine (PDF)](monograph/monograph.pdf) · [Workings, the companion volume (PDF)](monograph/workings.pdf) · [Exact statements](monograph/thiele_machine_math_spec.pdf) · [Plain-text introduction](THIELE_MACHINE.txt) · [Formal development](coq/README.md) · [Reproduction](docs/REPRODUCTION.md)

## What it shows

The results below are stated with their conditions in the exact statements, and the [proof map](monograph/checks/proof_map.md) says of each claim whether it is shown, chosen, assumed, cited, a thesis or a belief.

- **Settling costs.** On a finite machine, take a threshold the reading can reach and can never drop below again. If an instruction takes one more start across it while keeping all the old ones inside, two starts must share a destination under that instruction. A price on such an instruction gives a toll. In a lossless implementation the old difference must survive elsewhere.
- **Reading your own box has four prices.** A machine that skips work it has already paid for pays in fresh editions, a box that comes down, room for every value checked, or wrong answers. Under two stated conditions there is no fifth.
- **One machine can stand on another's settled box.** The pair is again a Thiele machine, the box below stays up, and a tower pays at least one at every level. Put together in a line and side by side, machines obey the laws you would hope for but one, which holds one way only, and where it gives is shown.
- **How long can a sealed memory protect half of a pair?** Keep one half safe. Give the other half 1,000 qubits. Every tick each of those qubits has an independent 1% chance of a phase flip. Allow controls that preserve the uniform mixture, with no fresh qubits or outside record. Require at least a 90% chance of passing the final Bell test. The [entropy calculation](research/papers/sealed_dephasing.pdf) gives at most 45,718 ticks. Setting aside what must survive the last tick brings that down to 45,694. Each reset or fresh qubit adds at most one bit to the allowance under the paper's supply rules.
- **How large a reusable drawer has to be.** Count the possible histories arriving at a visible stop on the next tick. If at most two can share each drawer setting, five arrivals need three settings. With a cap of K, divide the arrivals by K and round up. Repeating that count gives the exact room at each stop and tick. [Claim 63f](monograph/checks/proof_map.md)
- **Time, room and erasure on a chain.** Lay S pennies beside a strip of numbered squares. Each square needs its predecessor occupied before a penny can go on it. A lift without that predecessor costs a mark. With S ≥ 2 and M marks, the last square you can reach is exactly 2^S − 1 + M·2^(S−2). If you must run at the fastest counting bound of 2N − S ticks for N squares, the wall is S(S+1)/2 + (S−1)M. Between those extremes a price list gives the minimum ticks for each reachable answer. The zero-mark reach bound comes from Bennett and Li, Tromp and Vitányi. Knill gives the zero-mark clean recurrence. Yokoyama also gives the marked clean distance. [Strip proof](monograph/checks/ch22_toll.v) · [Price list and attribution](research/papers/room_time_erasure.pdf)
- **What can share a register?** Allow a slot to hold two answers combined by XOR, so that adding either one again leaves the other. With no erasures the maximum reach stays the same for every register count. The proof reconstructs a penny play containing every whole answer on the final mixing board. Its clock can differ. With five slots the first difference in reaching a square is at 29, at 89 ticks against 91. Ask for square 16 with the other four slots empty and the times are [67 against 71](research/frame/overlap.md). With one or more erasures the exact reach buys one extra mark's stretch. Two slots and one mark reach square 5, where pennies stop at 4. [Reconstruction and exact reach](monograph/checks/ch22_mixexact.v) · [Clock proof and play](monograph/five_register_clock.tex)
- **A root you can hand to the next calculation.** On a 15-node tree, finish with the root alone and five slots empty. Six pennies need 53 moves. Mixing lets you finish in 51. Give the calculation a separate output bit and both can copy the root and clean up in 49. On a four-bit carry-lookahead adder with three scratch bits, both schedules take 39 logical gates. [Branching plays, circuit counts and finish conditions](research/uncomputation/branching-results.md)
- **How the tree grows.** Reaching the root of a complete binary tree of positive height h needs h + 2 pennies when erasures are available. In that room the bill is h − 5 marks at heights 6–35, h − 4 at 36–66 and h − 3 at 67–133. To leave only the root and spend zero marks, supply the minimum room for that clean finish. For N nodes there is a schedule taking at most N² ticks at every height. Its smaller bound of 3.29 × 3^h ticks holds through height 133 and fails at 134. This answers the polynomial-time question for minimum clean space posed by Komarath, Sarma and Sawlani. [Yokoyama Lab also proved a polynomial bound](research/frame/tree_stocks.md#another-proof-of-polynomial-time). [Room and mark counts](monograph/tree_room.tex) · [Clock of the construction](monograph/tree_threshold_clock.tex)
- **What a run computes is what it settles.** Ask any yes-or-no question about where a machine is. Its answer is kept from a place when every later look agrees. A run leaves something kept that was open at its start exactly when no run leads from where it ends back to where it began, and every record read off the machine that never comes down rises only on such a run. By Turing's definition of 1936, by the stopping definition and by Putnam's and Gold's limit definition, a machine computes an answer exactly when a named question turns to yes and is kept. So with "computes" meaning what a run comes to keep, which is a chosen meaning and labeled as one, a machine that computes anything is a Thiele machine once the moves with no way back are priced, and meets every line but the toll at no price. On finitely many states with no two arrows meeting nothing is computed. Proved in Coq for any machine with any moves ([`ch23_what_a_run_computes.v`](monograph/checks/ch23_what_a_run_computes.v)) and tried on every small machine.
- **An engine that runs this way.** In [`tower/`](tower/README.md), finished work shuts into a point with a receipt, nothing above moves until it has, and a move may keep a bucket if a guard confirms it. Run on this repository's own checks with `make tower`, it gives the same verdict as the test suite, and after a change to the comments of a proof file it does not recompile it, where a check keyed by the file's exact text does.

The proofs carry no axioms of their own. Where a check uses Coq's standard real numbers, the proof map says so.

## What connects the results?

Take two machines with four places each. Try every sequence of buttons. From matching starts their lids always agree, and so do their bills. Give each machine a wheel with 21 settings. Fix its wiring once. After every press it must show the correct internal state and let you undo the press given the button. One can promise ten presses. The other can promise only three. [Claim 92d](monograph/button_room.tex) counts where the old states can go and gives a wiring that attains the count. You can reproduce the comparison with `python research/frame/button_room.py`.

The [Thiele reading](research/frame/ButtonLaw.v) explains why room must grow. Take a sequence that raises the reading from an allowed start. Every later step preserves that distinction from the start. A finite lossless machine whose reachable states stopped growing could run the same sequence around a cycle and get back to the start. With d allowed starts and a promise of T presses we therefore need at least d + T distinct whole states. The price rule charges for an instruction capable of raising the reading. The [exact count](research/frame/OutsideRoom.lean) uses the full transition table to work out how quickly the room runs out.

A noisy memory poses a different question. How much of the distinction can survive? [One inequality](research/frame/TwoBudgets.lean) relates two quantities on every step, the signal that is lost and the room spent to protect it. For fixed independent sign noise and a fixed margin above chance, the [card experiment and sealed quantum memory](research/frame/synthesis.md#the-bell-and-the-box) both give lifetimes of order n/ln n. The reader sees only the card. The quantum controls must preserve the uniform mixture. Each needs its own proof of the loss per step. The four defining rules alone supply no noise law.

Payment also raises a separate question. Did somebody else use the record? In [a fresh Ethereum sample](research/pointer/results-amendment-3.md), 13 of 14 paying transactions left at least one write that another sender used in a branch. In [two controlled Battlecode matches](research/pointer/paid/README.md), opponents received all 16 paid messages. Changing each message or its displayed fee changed no opposing command through round 30. The majority prediction failed that test. Other substitutions could matter.

## A result under review

Give two copies of the same machine different mail through Monday and identical mail from Tuesday on. How long can even the best reader tell their pasts apart? Each morning the postman replaces the same five qubits. The machine applies the same unitary operation each day. Independent noise then acts on every qubit, including the new five.

At retention 0.9 and tolerance 0.01, Baumann, Stein and Linnhoff-Popien's December draft puts the ceiling at about 2^245 steps. [Counting the age of each delivery](research/frame/weak_rate.md#what-does-this-change-for-five-incoming-wires) brings it down to **2^95**, however large the working memory. Their example lasts at least a million steps. The exact limit at five qubits per delivery is unknown.

Now increase the delivery size while keeping noise and tolerance fixed. The draft authors gave a construction and [asked on page S9](research/frame/weak_rate.md) whether any machine can beat its limiting rate. The [proposed upper bound](research/frame/collective_rate.md) matches their rate. It uses [the same inequality as the alarm and the sealed pair](research/frame/collective_rate.md#which-shared-theorem-is-doing-the-work) on blocks of deliveries. Independent review and comparison with subsequent work are pending.

## The picture

Mark the crossing three across and two up on squared paper. Your friend can find it from those directions even if you rub out the ink. Give that place a question with two possible answers. Begin with it open. Either answer can shut it. What would the moves have to look like for the next person to rely on the answer still being there?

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

The [completion register](PROJECT_INDEX.md#tier-1) tracks outstanding proofs, evidence and publication checks. Run `make closure-status` to see what remains. A routine build can pass while those questions are open. [Final verification](docs/ASSURANCE.md#completion) requires a successful `make closure` and full review of the same revision.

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

[`TECHNICAL_DISCLOSURE.md`](TECHNICAL_DISCLOSURE.md) records the disclosed concepts, their dates, and where readers can check them. The [patent pledge](PATENT_PLEDGE.md) is my commitment not to sue anyone for patent infringement over using, building or describing any of it, unless they sue first.

## The results one at a time

Each of these holds under the conditions stated with it.

- **The point and its surroundings.** Let a point close and stay fixed. If the whole step keeps distinct starts apart, the surroundings at the first closing are somewhere no already-shut start could have sent them. Continuing from there visits a fresh outside state on every tick. Finitely many shut settings give the same conclusion when they share an outside update. Infinitely many shut settings can themselves hold the whole history. [Claims 117h and 117i](monograph/checks/proof_map.md)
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
- **The same computing power.** Give any Turing machine a box that its first step puts up and a price of one on every step, and it is a Thiele machine that computes exactly what the Turing machine computes. One fixed Thiele machine runs every finite Turing table it is handed, on any input. Going the other way, a Thiele machine whose step, price and reading a program can work out is run by a finite Turing table, so the two compute the same things. What the Thiele machine adds is the box and the price, not more answers. Built and proved in Coq from this repository's own definitions, with no outside library and no axioms ([`coq/kernel/computability/`](coq/kernel/computability/README.md)).
- **In a line and side by side.** Read as up when both are, standing one machine on another gives the same machine whichever two of three are joined first, and a machine with one state and no moves changes nothing under one, on one or beside one. Side by side, read the same way, is the same machine either way round and grouped either way. Standing on is not: a cup on a machine that never says yes is not that machine on a cup. Two stacks side by side take every step a pair standing on a pair takes, or the step was held back, and once both lower machines read yes the two agree step for step.

The theses are labeled as theses, among them the pointer thesis and the Thiele thesis. I use a chosen meaning of computing here: what a run computes is what it comes to keep that it didn't keep at its start. The Thiele thesis is that nothing in the world crowds itself: take anything physical together with everything it touches, spread the chances evenly over its states, and every step leaves them spread evenly. Grant it, and keeping an answer for good, on finitely many states, takes room outside whatever holds the answer. When that room comes from a heat bath that meets the other two conditions of the heat floor above, it costs heat; that floor needs only steps that keep the even spread, which the thesis grants.

## Publication and license

Devon Thiele (2026). To cite this repository, use [`CITATION.cff`](CITATION.cff).
[Publication record](https://doi.org/10.5281/zenodo.17316437) · [Tagged releases](https://github.com/sethirus/The-Thiele-Machine/releases)

I used large language models throughout to draft and revise the prose, mathematical notation, formal proofs and checking programs.

This checkout is source version **5.1.0**, dated December 11, 2026. Cite its Git revision to identify the exact files. Published editions are available under [Releases](https://github.com/sethirus/The-Thiele-Machine/releases).

The software is licensed under [Apache 2.0](LICENSE). The written documents, the exact statements and `THIELE_MACHINE.txt` among them, are licensed under CC-BY-SA-4.0.

Questions, objections and corrections: thethielemachine@gmail.com, or [open an issue](https://github.com/sethirus/The-Thiele-Machine/issues).

## Papers and working implementations

[Sealed quantum memory under dephasing (PDF)](research/papers/sealed_dephasing.pdf) and [Time, room and erasure (PDF)](research/papers/room_time_erasure.pdf) give specialist accounts. The [OpenQASM compiler and benchmark](research/uncomputation/README.md) compare five-slot circuits with published Unqomp. The [receipt service](tower/receipts.md) releases the exact edition that passed its check. The [registered observations](research/pointer/results.md) distinguish the revision a hosted service selected from a job that actually ran.

The original prediction that every priced write would be used failed. In the first Ethereum sample another sender acted on 99 of 211 priced writes within the window. We then changed the question and registered a [fresh test](research/pointer/results-amendment-3.md). Of 16 sampled transactions, 14 made priced records and 13 of those left at least one that passed. That's a result about transactions. Counting individual writes gave 72 of 119. The [certificate log check](research/pointer/results-ct.md) established inclusion. Independent action tied to that same signed head remains unconfirmed.
