import Lean
import AlarmMachine
import RefillMachine
open Lean

/-!
Which laws rest on the machine's definition and on the root theorem?

This follows the constants in each proof term, as Connected.lean does. It
stops at the libraries. A law must reach membership and a part of the root.
`planted` is the alarm's clock on the machine's runs with no membership and
no part of the root; the check must reject it.
-/

namespace Rooted

theorem planted {p : Prob} (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2)
    (tr : List AlarmMachine.Check) (pos : 0 < tr.length)
    (ok : (AlarmMachine.alarm p).read ((AlarmMachine.alarm p).run tr 0) ≤ 1/2) :
    (tr.length : ℝ) * Real.log (tr.length / 2) ≤
      (2 * Uniform.K p) * (Real.log 2 * ((AlarmMachine.alarm p).total tr : ℝ)) :=
  AlarmMachine.clock hp half tr pos ok

def libraries : List Name :=
  [`Mathlib, `Lean, `Init, `Std, `Batteries, `Aesop, `Qq, `QuantumInfo, `Plausible,
   `ProofWidgets, `ImportGraph, `LeanSearchClient, `Cli]

partial def reach (env : Environment) : List Name → NameSet → NameSet
  | [], seen => seen
  | n :: rest, seen =>
    if seen.contains n then reach env rest seen else
    let seen := seen.insert n
    let outside := match env.getModuleIdxFor? n with
      | some i => libraries.contains (env.header.moduleNames[i.toNat]!).getRoot
      | none => false
    if outside then reach env rest seen else
    match env.find? n with
    | none => reach env rest seen
    | some c =>
      let body := match c.value? with
        | some v => v.getUsedConstants
        | none => #[]
      reach env ((c.type.getUsedConstants ++ body).toList ++ rest) seen

/-- The definition of a member, the parts of the root, and what each model brings. -/
def marks : List Name :=
  [`System.Member, `System.Toll, `System.Grows, `System.Distinction,
   `System.root, `System.no_return, `System.toll_on_the_merge, `System.room_for_turns,
   `System.floor,
   `Alarm.clock, `Site.all, `Lifetime.order, `Linked.sealed_memory, `PairTest.local_loss,
   `Refill.paid, `Uniform.one, `TwoBudgets.logarithmic]

def heads : List Name :=
  [`AlarmMachine.law, `SealedMachine.law, `RefillMachine.law,
   `AlarmMachine.member, `AlarmMachine.clock, `AlarmMachine.checks_paid,
   `SealedMachine.member, `SealedMachine.linear, `SealedMachine.ceiling,
   `SealedMachine.attained,
   `RefillMachine.member, `RefillMachine.balance, `RefillMachine.paid,
   `RefillMachine.deliveries_needed,
   `Rooted.planted]

#eval show CoreM Unit from do
  let env ← getEnv
  for m in marks do
    unless env.contains m do throwError "missing {m}"
  for h in heads do
    unless env.contains h do throwError "missing {h}"
    let found := reach env [h] {}
    IO.println s!"{h}: {marks.filter found.contains}"

end Rooted
