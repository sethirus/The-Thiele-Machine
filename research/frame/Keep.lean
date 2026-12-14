import Blocks
import Waiting

/- Act on the live part alone, allowing a unital control that
   need not preserve the ordinary basis. -/
noncomputable section
open scoped MatrixMap
open Vote Blocks Waiting Finset
namespace Keep
variable {n q r N : ℕ} {R : Type} [Fintype R] [DecidableEq R]

def place (h : n+q+r=N) : Wire n × Wire q × Wire r ≃ Wire N :=
  (Equiv.prodAssoc _ _ _).symm.trans (slot h)

def lift (h : n+q+r=N) (c : CPTPMap (Wire n) (Wire n)) :=
  CPTPMap.ofEquiv (place h) ∘ₘ ((c.prod CPTPMap.id) ∘ₘ CPTPMap.ofEquiv (place h).symm)

theorem keep (h : n+q+r=N) (c : CPTPMap (Wire n) (Wire n)) (u : c.map 1 = 1) :
    (lift h c).map 1 = 1 := by
  change (CPTPMap.ofEquiv (place h)).map ((c.prod CPTPMap.id).map
    ((CPTPMap.ofEquiv (place h).symm).map 1)) = _
  rw [unit,extend_unit c u,unit]

theorem at_cell (h : n+q+r=N) (c : CPTPMap (Wire n) (Wire n)) (ρ : MState (R × Wire N))
    (i j : R) (x y : Wire n) (a b : Wire q) (z : Wire r) :
    (act (lift h c) ρ).m (i,slot h ((x,a),z)) (j,slot h ((y,b),z)) =
    ∑ u, ∑ v, c.map (Matrix.single u v 1) x y *
      ρ.m (i,slot h ((u,a),z)) (j,slot h ((v,b),z)) := by
  change (act (lift h c) ρ).m (i,place h (x,a,z)) (j,place h (y,b,z)) = _
  rw [lift,chain,chain,Blocks.rename,Equiv.symm_apply_apply,Equiv.symm_apply_apply,Blocks.extend]
  simp_rw [Blocks.rename]
  rfl

theorem works (h : n+q+r=N) (c : CPTPMap (Wire n) (Wire n)) {ρ : MState (R × Wire N)}
    {x : MState (R × Wire n)} (ok : ready h ρ x) :
    ready h (act (lift h c) ρ) (act c x) := by
  intro i j u v a b
  unfold rest
  simp_rw [at_cell]
  rw [sum_comm,entry]
  have eq (d : Wire n) :
      (∑ z : Wire r, ∑ e, c.map (Matrix.single d e 1) u v *
        ρ.m (i,slot h ((d,a),z)) (j,slot h ((e,b),z))) =
      ∑ e, c.map (Matrix.single d e 1) u v * rest h ρ i j d e a b := by
    rw [sum_comm]
    simp only [rest,mul_sum]
  unfold ready at ok
  simp_rw [eq,ok]
  by_cases e : a = quiet q ∧ b = quiet q <;> simp [e]

#print axioms keep
#print axioms at_cell
#print axioms works
end Keep
