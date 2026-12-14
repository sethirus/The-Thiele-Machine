import Parallel
open scoped Matrix ComplexOrder
open Spill HermitianMat
namespace Cut
variable {A : Type*} [Fintype A] [DecidableEq A]

theorem signs (X : H A) :
    (test X).mat * (test X).mat = (test X).mat ∧
    (test X).mat * (-X).mat = X⁻.mat ∧
    (1-test X).mat * X.mat = X⁺.mat := by
  let f := fun x : ℝ => if x < 0 then (1 : ℝ) else 0
  have m := mat_cfc_mul_apply X f id
  rw [cfc_id] at m
  have n : (test X).mat * (-X).mat = X⁻.mat := by
    rw [mat_neg, Matrix.mul_neg, test, ← m, negPart_eq_cfc_lt, ← mat_neg, ← cfc_neg_apply]
    congr 2
    funext t
    by_cases h : t < 0 <;> simp [f,h]
  refine ⟨?_, n, ?_⟩
  · rw [test, ← mat_cfc_mul_apply]
    congr 2
    funext t
    split <;> simp
  · rw [mat_neg, Matrix.mul_neg] at n
    rw [mat_sub, mat_one, Matrix.sub_mul, Matrix.one_mul, sub_eq_add_neg, n,
       ← mat_add, ← sub_eq_iff_eq_add.mp (HermitianMat.posPart_add_negPart X)]

theorem budget (W P : H A) (e : P.mat*P.mat=P.mat) :
    (W.conj (1-P).mat).trace + (W.conj P.mat).trace = W.trace := by
  rw [trace_eq_re_trace, trace_eq_re_trace, trace_eq_re_trace,
    conj_apply_mat, conj_apply_mat, conjTranspose_mat, conjTranspose_mat,
    Matrix.trace_mul_cycle, Matrix.trace_mul_cycle P.mat, ← map_add,
    ← Matrix.trace_add, ← Matrix.add_mul]
  have f : (1-P).mat*(1-P).mat+P.mat*P.mat = 1 := by
    rw [mat_sub, mat_one]
    noncomm_ring [e]
  rw [f, Matrix.one_mul]

theorem limit {W X : H A} (w : 0 ≤ W) (lo : 0 ≤ W+X) (hi : 0 ≤ W-X)
    {a : ℝ} (ha : 0 < a) :
    ∃ U V : H A, 0 ≤ U ∧ 0 ≤ V ∧ U ≤ X⁺ ∧ V ≤ X⁻ ∧
      U ≤ a • W ∧ V ≤ a • W ∧ a*((X⁺-U).trace + (X⁻-V).trace) ≤ W.trace := by
  obtain ⟨e,n,p⟩ := signs X
  obtain ⟨U,u,ux,uw,bu⟩ := Parallel.clip w (posPart_nonneg X) lo hi _ p ha
  obtain ⟨V,v,vx,vw,bv⟩ := Parallel.clip w (negPart_nonneg X)
    (show 0 ≤ W+(-X) from hi) (show 0 ≤ W-(-X) by simpa using lo) _ n ha
  refine ⟨U,V,u,v,ux,vx,uw,vw,?_⟩
  have z := trace_nonneg (sub_nonneg.mpr (add_le_add bu bv))
  rw [trace_sub, trace_add, budget W _ e, trace_add, trace_smul, trace_smul, ← mul_add] at z
  exact sub_nonneg.mp z
#print axioms signs
#print axioms budget
#print axioms limit
end Cut
