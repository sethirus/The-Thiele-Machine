import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import CollectiveWash

/- Two letter bits (write?, value), one flip bit and k-3 remainder
   bits. The second bit is retained even when write? is false.
   Work strings are in coordinates (majority pole, rank). -/
namespace CollectivePort

abbrev Box (s d : ℕ) := (Bool × Bool) × Bool × Fin s × Bool × Fin d
variable {s d : ℕ}

def move (p : 0 < d) (x : Box s d) : Box s d :=
  let target := if x.1.1 then x.1.2 else x.2.1
  let i := x.2.2.1
  (x.1, target, ⟨i.val / d,(Nat.div_le_self _ _).trans_lt i.isLt⟩,
    x.2.1 ^^ target, ⟨i.val % d, Nat.mod_lt _ p⟩)

def fresh (x : Box s d) := x.2.2.2.1 = false ∧ x.2.2.2.2.val = 0

def recover (x : Box s d) :=
  (x.1, x.2.2.2.1 ^^ x.2.1, x.2.2.2.2.val + d*x.2.2.1.val)

theorem back (p : 0 < d) (x : Box s d) :
    recover (move p x) = (x.1, x.2.1, x.2.2.1.val) := by
  simp [move,recover,Nat.mod_add_div]

theorem permutation (s : ℕ) (p : 0 < d) :
    ∃ e : Equiv.Perm (Box s d), ∀ x, fresh x → e x = move p x := by
  have inj : Set.InjOn (move p) {x : Box s d | fresh x} := by
    intro x hx y hy same
    have eq := congrArg recover same
    rw [back,back,Prod.mk.injEq] at eq
    have he := Prod.mk.inj eq.2
    change fresh x at hx
    change fresh y at hy
    exact Prod.ext eq.1 (Prod.ext he.1 (Prod.ext (Fin.ext he.2)
      (Prod.ext (hx.1.trans hy.1.symm) (Fin.ext (hx.2.trans hy.2.symm)))))
  obtain ⟨f,h⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq
    (t := Finset.univ) (by simp) (fun _ _ => Finset.mem_univ _) inj
  let e : (Finset.univ : Finset (Box s d)) ≃ Box s d :=
    ⟨Subtype.val,fun x => ⟨x,Finset.mem_univ _⟩, fun _ => rfl,fun _ => rfl⟩
  exact ⟨f.trans e,h⟩

end CollectivePort
#print axioms CollectivePort.back
#print axioms CollectivePort.permutation
