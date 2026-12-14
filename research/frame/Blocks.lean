import Bank

noncomputable section
open scoped MatrixMap Matrix Kronecker
open SealedMemory
namespace Blocks
variable {R A B E : Type} [Fintype R] [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq R] [DecidableEq A] [DecidableEq B] [DecidableEq E]

def act (c : CPTPMap A B) (ρ : MState (R × A)) :=
  ((CPTPMap.id (dIn := R)).prod c) ρ

theorem chain (c : CPTPMap A B) (d : CPTPMap B E) (ρ : MState (R × A)) :
    act (d ∘ₘ c) ρ = act d (act c ρ) := by rw [act,prod_comp,CPTPMap.compose_eq]; rfl

theorem rename (e : A ≃ B) (ρ : MState (R × A)) (i j : R) (a b : B) :
    (act (CPTPMap.ofEquiv e) ρ).m (i,a) (j,b) = ρ.m (i,e.symm a) (j,e.symm b) := by
  change (MatrixMap.id R ℂ ⊗ₖₘ MatrixMap.submatrix ℂ e.symm) ρ.m (i,a) (j,b) = _
  rw [MatrixMap.id_kron_submatrix]; rfl

theorem unit (e : A ≃ B) : (CPTPMap.ofEquiv e).map 1 = 1 := by
  ext i j
  change (1 : Matrix A A ℂ) (e.symm i) (e.symm j) = _
  simp [Matrix.one_apply]

theorem entry (c : CPTPMap A B) (ρ : MState (R × A)) (i j : R) (x y : B) :
    (act c ρ).m (i,x) (j,y) =
    ∑ a, ∑ b, c.map (Matrix.single a b 1) x y * ρ.m (i,a) (j,b) := by
  change (MatrixMap.id R ℂ ⊗ₖₘ c.map) ρ.m (i,x) (j,y) = _
  rw [MatrixMap.kron_def]
  simp [Matrix.single, ite_and]

theorem extend (c : CPTPMap A B) (ρ : MState (R × A × E)) (i j : R) (x y : B) (s t : E) :
    (act (c.prod CPTPMap.id) ρ).m (i,x,s) (j,y,t) =
    ∑ a, ∑ b, c.map (Matrix.single a b 1) x y * ρ.m (i,a,s) (j,b,t) := by
  rw [entry]
  have u (a b : A) (v w : E) :
      (c.prod (CPTPMap.id (dIn := E))).map (Matrix.single (a,v) (b,w) 1) (x,s) (y,t) =
      if v = s ∧ w = t then c.map (Matrix.single a b 1) x y else 0 := by
    change (c.map ⊗ₖₘ MatrixMap.id E ℂ) _ (x,s) (y,t) = _
    rw [MatrixMap.kron_def]
    simp [Matrix.single,ite_and,eq_comm]
  simp [Fintype.sum_prod_type,u,ite_and,ite_mul]

theorem extend_unit (c : CPTPMap A A) (u : c.map 1 = 1) :
    (c.prod (CPTPMap.id (dIn := E))).map 1 = 1 := by
  change (c.map ⊗ₖₘ MatrixMap.id E ℂ) 1 = 1
  rw [← Matrix.one_kronecker_one, MatrixMap.kron_map_of_kron_state, u]
  simp

#print axioms chain
#print axioms rename
#print axioms unit
#print axioms entry
#print axioms extend
#print axioms extend_unit
end Blocks
