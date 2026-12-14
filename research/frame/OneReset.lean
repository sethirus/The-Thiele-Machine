import Delivery
import Move

/- A concrete channel for one wipe. Keep both reference indices. -/
noncomputable section
open scoped Matrix MatrixMap Kronecker
open Bank PairTest Delivery
namespace OneReset
variable {k n : ℕ}

def insert (e : Wire k × Bool ≃ Wire n) (i : Wire k) : Wire n := e (i,false)

theorem inj (e : Wire k × Bool ≃ Wire n) : Function.Injective (insert e) :=
  fun _ _ h => congrArg Prod.fst (e.injective h)

def channel (e : Wire k × Bool ≃ Wire n) :=
  iso _ (picked (inj e)) ∘ₘ CPTPMap.traceRight ∘ₘ CPTPMap.ofEquiv e.symm

theorem cell (e : Wire k × Bool ≃ Wire n) (X : Matrix (Wire n) (Wire n) ℂ)
    (a b : Wire k) (i j : Bool) :
    (channel e).map X (e (a,i)) (e (b,j)) =
      if i = false ∧ j = false then ∑ v : Bool, X (e (a,v)) (e (b,v)) else 0 := by
  change (pick (insert e) * (X.submatrix e e).traceRight * (pick (insert e))ᴴ)
    (e (a,i)) (e (b,j)) = _
  cases i <;> cases j <;>
    simp [Matrix.mul_apply, Matrix.traceRight, pick, insert, ite_mul, mul_ite,
      apply_ite (star : ℂ → ℂ)]

theorem joint (e : Wire k × Bool ≃ Wire n) (ρ : Joint n) (s t : Safe)
    (a b : Wire k) (i j : Bool) :
    (((CPTPMap.id (dIn := Safe)).prod (channel e)) ρ).m (s,e (a,i)) (t,e (b,j)) =
      if i = false ∧ j = false then ∑ v : Bool, ρ.m (s,e (a,v)) (t,e (b,v)) else 0 := by
  change (MatrixMap.id Safe ℂ ⊗ₖₘ (channel e).map) ρ.m (s,e (a,i)) (t,e (b,j)) = _
  rw [MatrixMap.kron_def]
  cases i <;> cases j <;>
    simp [cell, Matrix.single, ite_and, ite_mul, Finset.sum_add_distrib,
      add_mul]

theorem wipe (e : Wire k × Bool ≃ Wire n) (ρ : Joint n) :
    Work ρ (((CPTPMap.id (dIn := Safe)).prod (channel e)) ρ) 1 := by
  refine Work.wipe (Work.idle ρ) e (Ket.basis false) ?_
  apply MState.ext_m
  ext ⟨⟨s,a⟩,i⟩ ⟨⟨t,b⟩,j⟩
  change (((CPTPMap.id (dIn := Safe)).prod (channel e)) ρ).m (s,e (a,i)) (t,e (b,j)) =
    (∑ v : Bool, ρ.m (s,e (a,v)) (t,e (b,v))) * (MState.pure (Ket.basis false)).M.val i j
  have coeff : (MState.pure (Ket.basis false)).M.val i j =
      if i = false ∧ j = false then 1 else 0 := by
    simp only [MState.pure, Matrix.vecMulVec_apply, Ket.basis, Ket.to_bra,
      Braket.instFunLikeKet, Braket.instFunLikeBra]
    split_ifs <;> simp_all [eq_comm]
  rw [joint, coeff]
  split <;> simp


/-- Erase a fixed ordinary digit of a basis encoding. A digit shared
    by both logical values costs one reset and leaks no logical index. -/
theorem onCode (e : Wire k × Bool ≃ Wire n)
    {f g : Bit → Wire n} (hf : Function.Injective f) (hg : Function.Injective g)
    (d : Bool) (a : Bit → Wire k)
    (old : ∀ x, f x = e (a x,d)) (new : ∀ x, g x = e (a x,false)) :
    channel e ∘ₘ iso _ (picked hf) = iso _ (picked hg) := by
  apply CPTPMap.ext
  apply LinearMap.ext
  intro X
  change (channel e).map (pick f * X * (pick f)ᴴ) = pick g * X * (pick g)ᴴ
  ext i j
  obtain ⟨⟨s,b⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨t,c⟩,rfl⟩ := e.surjective j
  rw [cell]
  cases b <;> cases c <;> cases d <;>
    simp [Matrix.mul_apply, pick, old, new, ite_mul, mul_ite, ite_and,
      apply_ite (star : ℂ → ℂ)]

#print axioms onCode
#print axioms cell
#print axioms joint
#print axioms wipe
end OneReset
