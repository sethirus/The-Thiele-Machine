# kernel/computability

Thiele machines and Turing machines compute the same things, proved both
ways, with one universal machine that runs every finite Turing table. All
of it is built here from the repository's own Turing machine model
(`foundation/ProperSubsumption.v`) and Thiele machine definition
(`foundation/AxCore.v`, `foundation/AxThiele.v`), with no outside library
and no axiom: every result below is closed under the global context.

The programs are written in W, a small structured while-language
(increment, decrement, sequence, test for zero, loop while non-zero) over
numbered registers. W is only a way to write the universal machine as a
readable program. `WTuring.v` compiles every W program to a finite Turing
table and proves the table halts exactly when the program does, so nothing
here rests on W being trusted.

## Files

| File | Purpose |
|---|---|
| `WLang.v` | The language W: statements, big-step execution, a small-step machine, and their agreement (`exec_iff_halts`); execution is deterministic (`exec_deterministic`) |
| `WLib.v` | Proof rules for W programs (`runs_seq`, `runs_ifz`, `runs_while`), macros with proved specifications (clear, move, copy, pairing, list cons and uncons, absolute difference), and the pairing code with its inverse (`unp_pr`, `ldec_lcode`) |
| `WTuring.v` | Finite Turing tables (`ftm`, `ftm_delta`, `tabulate_ok`) and the compiler from W to a finite table: registers kept as unary columns on the tape; the table halts exactly when the program does, with the registers read back from its tape (`w_to_turing`) |
| `UInterp.v` | The interpreter `U`, a W program that runs any finite Turing table on any input, both given as numbers: it halts exactly when the table halts, holding the tape the table halts with (`U_correct`) |
| `Universal.v` | The universal Turing machine `UTM`, `U` compiled to one fixed finite table (`universal_turing_machine`), and the universal Thiele machine, `UTM` with the tick lift of `nfi/TuringComplete.v` (`universal_thiele_machine`) |
| `Converse.v` | The converse: a Thiele machine whose step, price and reading are computed by programs is simulated by a finite Turing table (`effective_run_simulated`); a relation it computes is computed by a finite table (`effective_thiele_turing`) and by the universal machine (`universal_runs_effective`) |
| `Dialogue.v` | Press by press: a tape clerk (an opening table and a press table that keep their tape between presses) for a Thiele machine with effective rules reports the running total price and the reading after every press (`effective_dialogue_clerk`); one finite table returns that pair for every prefix of a list of moves (`effective_dialogue_run`, `effective_dialogue_each_press`); a clerk compiled from W programs serves a box exactly when one W program computes every finite dialogue (`wclerk_iff_dialogue_program`, from `clerk_gives_dialogue_program` and `dialogue_program_gives_clerk`) |
| `TableClerk.v` | A clerk given by any two finite tables and any width: one fixed W program, built from the tables' codes and the width, keeps the input and the presses, spells each start tape exactly as `win` does, runs the opening and each press table through `U`, and reads the counters back off each halting tape; if the clerk serves a box, that program computes every finite dialogue (`table_clerk_gives_dialogue_program`), so some tape clerk serves a box exactly when one W program computes every finite dialogue (`tape_clerk_iff_dialogue_program`) |

## What the four results say together

1. `nfi/TuringComplete.v`, `thiele_computes`: what it means for a Thiele
   machine to compute a relation.
2. `nfi/TuringComplete.v`, `turing_complete`: every function a Turing
   machine computes, some Thiele machine computes.
3. `universal_thiele_machine`: one fixed Thiele machine computes, from a
   finite table and an input, exactly the tape that table halts with.
4. `effective_thiele_turing`: whatever a Thiele machine with effective
   rules computes, a finite Turing table computes.

So the two models have the same computing power. What the Thiele machine
adds is not more computable functions: it is the record that only rises
and the price of each move, which a Turing machine's transcript does not
show (`nfi/ShadowTuring.v`, `tm_lift_no_verifier`).

## Imports

The Coq standard library, `foundation/AxCore.v`, `foundation/AxThiele.v`,
`foundation/ProperSubsumption.v`, `nfi/ShadowTuring.v`,
`nfi/TuringComplete.v`, and each other in the order listed above.
