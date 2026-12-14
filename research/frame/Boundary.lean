import Blocks
import Waiting
import QuantumInfo.Finite.Entropy.SSA

/- Everything brought inside at the start has zero entropy. At the
   finish even a reader given the safe sees the same matrix. -/
noncomputable section
open scoped MatrixMap
open Vote Blocks Waiting Finset
namespace Boundary
variable {n q r N : ℕ} {R : Type} [Fintype R] [DecidableEq R]

def pack (n q : ℕ) : (R × Wire n) × Wire q ≃ R × Wire (n+q) :=
  (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (Bank.splitAt n q).symm)

def init (q : ℕ) (x : MState (R × Wire n)) : MState (R × Wire (n+q)) :=
  (x.prod (MState.pure (Ket.basis (quiet q)))).relabel (pack n q).symm

theorem entropy (q : ℕ) (x : MState (R × Wire n)) : Sᵥₙ (init q x) = Sᵥₙ x := by
  let y := MState.pure (Ket.basis (quiet q))
  have a := Sᵥₙ_subadditivity (x.prod y)
  have b := Sᵥₙ_triangle_ineq_one_way (x.prod y)
  simp only [MState.traceLeft_prod_eq,MState.traceRight_prod_eq,y,Sᵥₙ_of_pure_zero] at a b
  rw [init,Sᵥₙ_relabel]
  linarith

theorem start (q : ℕ) (x : MState (R × Wire n)) :
    ready (show n+q+0=n+q from rfl) (init q x) x := by
  intro i j u v a b
  have e (w : Wire n) (c : Wire q) (z : Wire 0) :
      slot (show n+q+0=n+q from rfl) ((w,c),z) = (Bank.splitAt n q).symm (w,c) := by
    change (Bank.splitAt (n+q) 0).symm ((Bank.splitAt n q).symm (w,c),z) = _
    funext t
    exact Fin.append_left ((Bank.splitAt n q).symm (w,c)) z t
  have d (i : R) (w : Wire n) (c : Wire q) :
      (pack (R:=R) n q).symm (i,(Bank.splitAt n q).symm (w,c)) = ((i,w),c) := by
    simp [pack]
  unfold rest
  simp_rw [e]
  rw [Fintype.sum_unique]
  change x.m ((pack n q).symm (i,_)).1 ((pack n q).symm (j,_)).1 *
    (MState.pure (Ket.basis (quiet q))).m ((pack n q).symm (i,_)).2 ((pack n q).symm (j,_)).2 = _
  rw [d,d]
  change x.m (i,u) (j,v) * (MState.pure (Ket.basis (quiet q))).M.val a b = _
  simp only [MState.pure, Matrix.vecMulVec_apply, Ket.basis, Ket.to_bra,
    Braket.instFunLikeKet, Braket.instFunLikeBra]
  split_ifs <;> simp_all [eq_comm]

def read (h : n+q+r=N) : CPTPMap (Wire N) (Wire n) :=
  CPTPMap.traceRight ∘ₘ (CPTPMap.traceRight ∘ₘ CPTPMap.ofEquiv (slot h).symm)

theorem trace {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ρ : MState (R × A × B)) (i j : R) (x y : A) :
    (act CPTPMap.traceRight ρ).m (i,x) (j,y) = ∑ b : B, ρ.m (i,x,b) (j,y,b) := by
  rw [entry]
  have f (u v : A × B) :
      CPTPMap.traceRight.map (Matrix.single u v 1) x y =
      ∑ b : B, (Matrix.single u v (1:ℂ)) (x,b) (y,b) := rfl
  simp_rw [f, sum_mul]
  simp_rw [show ∀ u : A × B, (∑ v : A × B, ∑ b : B,
      (Matrix.single u v (1:ℂ)) (x,b) (y,b) * ρ.m (i,u) (j,v)) =
      ∑ b : B, ∑ v : A × B, (Matrix.single u v (1:ℂ)) (x,b) (y,b) * ρ.m (i,u) (j,v)
      from fun _ => sum_comm]
  rw [sum_comm]
  simp [Matrix.single,ite_and,ite_mul]

theorem finish (h : n+q+r=N) {ρ : MState (R × Wire N)} {x : MState (R × Wire n)}
    (ok : ready h ρ x) : act (read h) ρ = x := by
  apply MState.ext_m
  ext ⟨i,u⟩ ⟨j,v⟩
  rw [read,chain,chain,trace]
  simp_rw [trace,Blocks.rename,Equiv.symm_symm]
  have f (a : Wire q) := ok i j u v a a
  unfold rest at f
  simp [f]

#print axioms entropy
#print axioms start
#print axioms trace
#print axioms finish
end Boundary
