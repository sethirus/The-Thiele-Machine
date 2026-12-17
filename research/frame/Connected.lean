import Lean
import Alarm
import Refill
import Lifetime
import advance.Kept
import ThieleBook.SealedMemory
open Lean

/-!
Which headline theorems rest on the shared two-budget theorems?

This follows the constants in each proof term. It stops at the libraries,
which cannot depend on a file in this folder. An import that a proof never
uses does not count.
-/

namespace Connected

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

def shared : List Name :=
  [`TwoBudgets.logarithmic, `TwoBudgets.upper, `TwoBudgets.spill, `TwoBudgets.mirror,
   `TwoBudgets.tilt, `TwoBudgets.accumulate]

def heads : List Name :=
  [`Alarm.clock, `Alarm.bill, `Alarm.risk, `Refill.balance, `Refill.both, `Refill.paid,
   `Lifetime.order, `Lifetime.sealed, `Kept.order, `Kept.sealed, `SealedMemory.sealed_memory]

#eval show CoreM Unit from do
  let env ← getEnv
  for h in heads do
    unless env.contains h do throwError "missing {h}"
    let found := reach env [h] {}
    IO.println s!"{h}: {shared.filter found.contains}"

end Connected
