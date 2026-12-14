import Cut
import PairTest
noncomputable section
open scoped Matrix ComplexOrder
open Spill HermitianMat PairTest
namespace Margin
variable {R A : Type*} [Fintype R] [Fintype A] [DecidableEq R] [DecidableEq A]
def W (x : MState (R × A)) := (1 : H R) ⊗ₖ x.traceLeft.M

theorem weight (x : MState (R × A)) (two : Fintype.card R = 2) :
    (W x).trace = 2 := by simp [W, trace_kronecker, trace_one, two]

variable (e : Bool ≃ R)
def flip (f : Bool) (i : Bool) := if f then !i else i
def sign (z : Bool) (i : Bool) : ℂ := if z && i then -1 else 1
def mask (e : Bool ≃ R) (A : Type*) [DecidableEq A] (f z : Bool) : Matrix (R × A) (R × A) ℂ :=
  Matrix.of fun i j => if j = (e (flip f (e.symm i.1)), i.2) then sign z (e.symm i.1) else 0

theorem entry (x : MState (R × A)) (f z i j : Bool) (s t : A) :
    (x.M.conj (mask e A f z)).mat (e i,s) (e j,t) =
    sign z i * x.m (e (flip f i),s) (e (flip f j),t) * star (sign z j) := by
  rw [conj_apply_mat, MState.mat_M]
  simp [mask, Matrix.mul_apply, ite_mul, apply_ite (starRingEnd ℂ), mul_ite]

theorem cell (x : MState (R × A)) (i j : Bool) (s t : A) :
    (W x).mat (e i,s) (e j,t) = (if i = j then 1 else 0) *
      (x.m (e true,s) (e true,t) + x.m (e false,s) (e false,t)) := by
  change ((1 : H R) ⊗ₖ x.M.traceLeft).mat _ _ = _
  rw [kronecker_mat, mat_one, traceLeft_mat, MState.mat_M]
  simp [Matrix.one_apply, Matrix.traceLeft, ← e.sum_comp]

theorem both (x : MState (R × A)) (two : Fintype.card R = 2) :
    0 ≤ W x ∧ 0 ≤ W x + pt x ∧ 0 ≤ W x - pt x := by
  let e : Bool ≃ R := Fintype.equivOfCardEq (by simp [two])
  have a : W x - pt x = x.M.conj (mask e A true true) := by
    apply HermitianMat.ext
    ext ⟨i,s⟩ ⟨j,t⟩
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [mat_sub, Matrix.sub_apply, cell, entry]
    simp only [pt, mat_mk, Matrix.of_apply]
    cases i <;> cases j <;> simp [sign,flip]
  have b : W x + pt x = x.M + x.M.conj (mask e A false true) + x.M.conj (mask e A true false) := by
    apply HermitianMat.ext
    ext ⟨i,s⟩ ⟨j,t⟩
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    simp only [mat_add, Matrix.add_apply, cell, entry]
    simp only [pt, mat_mk, Matrix.of_apply, MState.mat_M]
    cases i <;> cases j <;> simp [sign,flip] <;> ring
  rw [a,b]
  exact ⟨zero_le_iff.mpr (Matrix.PosSemidef.one.PosSemidef_kronecker x.traceLeft.psd),
    add_nonneg (add_nonneg x.nonneg (conj_nonneg _ x.nonneg)) (conj_nonneg _ x.nonneg),
    conj_nonneg _ x.nonneg⟩

theorem retain (x : MState (R × A)) (two : Fintype.card R = 2) {δ : ℝ} (h : 0 < δ) :
    ∃ U V : H (R × A),
      0 ≤ U ∧ 0 ≤ V ∧ U ≤ (pt x)⁺ ∧ V ≤ (pt x)⁻ ∧
      U ≤ (4/δ) • W x ∧ V ≤ (4/δ) • W x ∧
      ((pt x)⁺-U).trace + ((pt x)⁻-V).trace ≤ δ/2 := by
  obtain ⟨w,lo,hi⟩ := both x two
  obtain ⟨U,V,u,v,ux,vx,uw,vw,c⟩ := Cut.limit w lo hi (show 0 < 4/δ by positivity)
  refine ⟨U,V,u,v,ux,vx,uw,vw,?_⟩
  rw [weight x two, div_mul_eq_mul_div, div_le_iff₀ h] at c
  linarith
#print axioms weight
#print axioms entry
#print axioms cell
#print axioms both
#print axioms retain
end Margin
