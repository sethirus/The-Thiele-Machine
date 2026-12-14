import Waiting
import Blocks

/- Use the next waiting zero, changing the division between active and
   unused positions. This is a permutation of the enlarged register. -/
noncomputable section
open Vote Waiting Blocks Finset
namespace Issue
variable {n q r N : ℕ} {R : Type} [Fintype R] [DecidableEq R]

def received (x : MState (R × Wire n)) (y : MState (R × Wire (n+1))) :=
  ∀ i j u v c d, y.m (i,(Bank.splitAt n 1).symm (u,c)) (j,(Bank.splitAt n 1).symm (v,d)) =
    if c = quiet 1 ∧ d = quiet 1 then x.m (i,u) (j,v) else 0

def redivide (n q : ℕ) : Wire (n+1) × Wire q ≃ Wire n × Wire (1+q) :=
  ((Equiv.prodCongr (Bank.splitAt n 1) (Equiv.refl _)).trans
    (Equiv.prodAssoc _ _ _)).trans (Equiv.prodCongr (Equiv.refl _) (Bank.splitAt 1 q).symm)

def pull (h : n+(1+q)+r=N) (g : n+1+q+r=N) : Equiv.Perm (Wire N) :=
  ((slot g).symm.trans (Equiv.prodCongr (redivide n q) (Equiv.refl _))).trans (slot h)

theorem pull_slot (h : n+(1+q)+r=N) (g : n+1+q+r=N) (u : Wire n)
    (a : Wire q) (z : Wire r) (c : Wire 1) :
    pull h g (slot g (((Bank.splitAt n 1).symm (u,c),a),z)) =
      slot h ((u,(Bank.splitAt 1 q).symm (c,a)),z) := by
  simp [pull,redivide]

theorem zeros (c : Wire 1) (a : Wire q) :
    (Bank.splitAt 1 q).symm (c,a) = quiet (1+q) ↔ c = quiet 1 ∧ a = quiet q := by
  rw [Equiv.symm_apply_eq]
  change (c,a) = (quiet 1,quiet q) ↔ _
  simp

theorem use (h : n+(1+q)+r=N) (g : n+1+q+r=N) {x : MState (R × Wire n)}
    {y : MState (R × Wire (n+1))} {ρ : MState (R × Wire N)}
    (ok : ready h ρ x) (new : received x y) :
    ready g (act (CPTPMap.ofEquiv (pull h g).symm) ρ) y := by
  intro i j u v a b
  obtain ⟨⟨u,c⟩,rfl⟩ := (Bank.splitAt n 1).symm.surjective u
  obtain ⟨⟨v,d⟩,rfl⟩ := (Bank.splitAt n 1).symm.surjective v
  unfold rest
  simp_rw [Blocks.rename,Equiv.symm_symm,pull_slot]
  rw [← rest,ok,new]
  simp only [zeros]
  split_ifs <;> first | rfl | tauto

#print axioms use
end Issue
