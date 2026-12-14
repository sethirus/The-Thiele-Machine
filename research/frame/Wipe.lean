import Window
import Boundary
import OneReset

/- Show that a genuine local reset is in the schedule language.
   The new bit arrives as a zero. Exchanging its label with the one
   to clear and forgetting the old one has the specified matrix. -/
noncomputable section
open scoped MatrixMap
open Vote Waiting Blocks Window Finset
namespace Wipe
variable {n m k b : ℕ} {R : Type} [Fintype R] [DecidableEq R]

theorem arrive (x : MState (R × Wire n)) :
    Issue.received x (Boundary.init 1 x) := by
  have a := Boundary.start 1 x
  intro i j u v c d
  have h := a i j u v c d
  unfold rest at h
  rw [Fintype.sum_unique] at h
  have e (w : Wire n) (t : Wire 1) (z : Wire 0) :
      slot (show n+1+0=n+1 from rfl) ((w,t),z) = (Bank.splitAt n 1).symm (w,t) := by
    funext s
    exact Fin.append_left ((Bank.splitAt n 1).symm (w,t)) z s
  rw [e,e] at h
  exact h

def slots (e : Wire k × Bool ≃ Wire n) : Wire (n+1) ≃ Wire k × Bool × Bool :=
  ((Bank.splitAt n 1).trans (Equiv.prodCongr e.symm Bank.bit)).trans (Equiv.prodAssoc _ _ _)

def swap (e : Wire k × Bool ≃ Wire n) : Equiv.Perm (Wire (n+1)) :=
  ((slots e).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))).trans
    (slots e).symm

theorem swap_bit (e : Wire k × Bool ≃ Wire n) (x : Wire k) (i j : Bool) :
    swap e ((Bank.splitAt n 1).symm (e (x,i), Bank.bit.symm j)) =
      (Bank.splitAt n 1).symm (e (x,j), Bank.bit.symm i) := by
  simp [swap, slots]

theorem correct (e : Wire k × Bool ≃ Wire n) (x : MState (R × Wire n)) :
    Retire.retired
      (act (CPTPMap.ofEquiv (swap e).symm) (Boundary.init 1 x))
      (act (OneReset.channel e) x) := by
  intro i j u v
  obtain ⟨⟨u,s⟩,rfl⟩ := e.surjective u
  obtain ⟨⟨v,t⟩,rfl⟩ := e.surjective v
  rw [← Equiv.sum_comp Bank.bit.symm]
  have h := arrive x
  unfold Issue.received at h
  have q (z : Bool) : Bank.bit.symm z = quiet 1 ↔ z = false :=
    Bank.bit.symm_apply_eq.trans Iff.rfl
  simp_rw [Blocks.rename,Equiv.symm_symm,swap_bit,h,q]
  change ((MatrixMap.id R ℂ ⊗ₖₘ (OneReset.channel e).map) x.m)
    (i,e (u,s)) (j,e (v,t)) = _
  rw [MatrixMap.kron_def]
  cases s <;> cases t <;>
    simp [OneReset.cell, Matrix.single, ite_and, ite_mul, sum_add_distrib, add_mul]

theorem replace (e : Wire k × Bool ≃ Wire n) {x : MState (R × Wire m)}
    {y : MState (R × Wire n)} (w : Work x y b) :
    Work x (act (OneReset.channel e) y) (b+1) :=
  Work.drop (Work.operate (Work.receive w (arrive y)) _ (unit _)) (correct e y)

#print axioms arrive
#print axioms correct
#print axioms replace
end Wipe
