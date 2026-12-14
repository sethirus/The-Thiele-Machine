import Waiting
import Blocks

/- Drop a live wire from the interface. Its state remains in the
   sealed box. This step alone does not provide a clean replacement. -/
noncomputable section
open Vote Waiting Blocks Finset
namespace Retire
variable {n q r N : ℕ} {R : Type} [Fintype R] [DecidableEq R]

def retired (x : MState (R × Wire (n+1))) (y : MState (R × Wire n)) :=
  ∀ i j u v, y.m (i,u) (j,v) = ∑ c : Wire 1,
    x.m (i,(Bank.splitAt n 1).symm (u,c)) (j,(Bank.splitAt n 1).symm (v,c))

def past (n q r : ℕ) : (Wire n × Wire q) × Wire (1+r) ≃ (Wire (n+1) × Wire q) × Wire r :=
  (Equiv.prodCongr (Equiv.refl _) (Bank.splitAt 1 r)).trans
    ((Equiv.prodProdProdComm _ _ _ _).trans
      ((Equiv.prodCongr (Bank.splitAt n 1).symm (Equiv.refl _)).trans
        (Equiv.prodAssoc _ _ _).symm))

def pull (h : n+1+q+r=N) (g : n+q+(1+r)=N) : Equiv.Perm (Wire N) :=
  ((slot g).symm.trans (past n q r)).trans (slot h)

theorem pull_slot (h : n+1+q+r=N) (g : n+q+(1+r)=N) (u : Wire n)
    (a : Wire q) (z : Wire r) (c : Wire 1) :
    pull h g (slot g ((u,a),(Bank.splitAt 1 r).symm (c,z))) =
      slot h (((Bank.splitAt n 1).symm (u,c),a),z) := by
  simp [pull,past]

theorem discard (h : n+1+q+r=N) (g : n+q+(1+r)=N) {x : MState (R × Wire (n+1))}
    {y : MState (R × Wire n)} {ρ : MState (R × Wire N)}
    (ok : ready h ρ x) (endbit : retired x y) :
    ready g (act (CPTPMap.ofEquiv (pull h g).symm) ρ) y := by
  intro i j u v a b
  unfold rest
  rw [← Equiv.sum_comp (Bank.splitAt 1 r).symm,Fintype.sum_prod_type]
  simp_rw [Blocks.rename,Equiv.symm_symm,pull_slot]
  have part (c : Wire 1) := ok i j ((Bank.splitAt n 1).symm (u,c))
    ((Bank.splitAt n 1).symm (v,c)) a b
  unfold rest at part
  unfold retired at endbit
  simp_rw [part,endbit]
  by_cases e : a = quiet q ∧ b = quiet q <;> simp [e]

#print axioms discard
end Retire
