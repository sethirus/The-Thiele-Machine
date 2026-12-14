import Spill
import Mathlib.Tactic.NoncommRing

/- A retained part from a least-squares split. No assumption that the
   marginal is invertible, or commutes with either sign of the input. -/
noncomputable section
open scoped Matrix ComplexOrder
open Spill HermitianMat
namespace Parallel
variable {A : Type*} [Fintype A] [DecidableEq A]

theorem reflexive (M : H A) :
    M.mat * (M.cfc (fun t => t⁻¹)).mat * M.mat = M.mat := by
  have e := mat_cfc_mul_apply M (fun t => t) (fun t => t⁻¹)
  have f := mat_cfc_mul_apply M (fun t => t*t⁻¹) (fun t => t)
  rw [cfc_id'] at e f
  rw [← e, ← f, show (fun t : ℝ => t*t⁻¹*t) = id by funext t; exact mul_inv_mul_cancel t, cfc_id]

theorem solve {D M : H A} (h : 0 ≤ D) (hm : D ≤ M) :
    ∃ K : Matrix A A ℂ, K * M.mat = D.mat := by
  let N := (M.cfc (fun t => t⁻¹)).mat
  let L := 1 - N * M.mat
  have z : M.mat * L = 0 := by
    unfold L
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc]
    exact sub_eq_zero.mpr (reflexive M).symm
  have q : D.mat * L = 0 := by
    ext i j
    let v : EuclideanSpace ℂ A := WithLp.toLp 2 (fun t => L t j)
    have hv : v ∈ M.ker := by
      rw [mem_ker_iff_mulVec_zero]
      funext k
      exact congrFun (congrFun z k) j
    have g := (mem_ker_iff_mulVec_zero D v).mp (ker_antitone h hm hv)
    exact congrFun g i
  refine ⟨D.mat * N, ?_⟩
  unfold L at q
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc] at q
  exact (sub_eq_zero.mp q).symm

theorem split {D W : H A} (h : 0 ≤ D) (w : 0 ≤ W) :
    ∃ (J : H A) (K : Matrix A A ℂ),
      0 ≤ J ∧ J ≤ D ∧ J ≤ W ∧ K * (D+W).mat = D.mat ∧
      D-J = (D+W).conj K := by
  obtain ⟨K,e⟩ := solve h (le_add_of_nonneg_right w)
  have f : (D+W).mat * Kᴴ = D.mat := by
    have t := congrArg Matrix.conjTranspose e
    rwa [Matrix.conjTranspose_mul, conjTranspose_mat, conjTranspose_mat] at t
  have z : K * D.mat = D.mat * Kᴴ := by
    calc
      _ = K * (D+W).mat * Kᴴ := by rw [Matrix.mul_assoc, f]
      _ = _ := by rw [e]
  have kw : K * W.mat = D.mat - K * D.mat := by
    rw [mat_add, Matrix.mul_add] at e
    exact eq_sub_of_add_eq' e
  have wk : W.mat * Kᴴ = D.mat - D.mat * Kᴴ := by
    rw [mat_add, Matrix.add_mul] at f
    exact eq_sub_of_add_eq' f
  let J := D - (D+W).conj K
  have first : J = D.conj (1-K) + W.conj K := by
    apply HermitianMat.ext
    simp only [J, mat_sub, mat_add, conj_apply_mat, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one]
    noncomm_ring [wk, kw, z]
  have last : W-J = (D+W).conj (1-K) := by
    apply HermitianMat.ext
    simp only [J, mat_sub, mat_add, conj_apply_mat, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one]
    noncomm_ring [wk, kw]
  refine ⟨J,K,?_,sub_le_self D (conj_nonneg _ (add_nonneg h w)),?_,e,sub_sub_cancel _ _⟩
  · rw [first]
    exact add_nonneg (conj_nonneg _ h) (conj_nonneg _ w)
  · rw [← sub_nonneg, last]
    exact conj_nonneg _ (add_nonneg h w)

/-- The two sign bounds supply one quadratic inequality. -/
theorem square (W X : H A) (P K : Matrix A A ℂ) :
    ((W+X).conj (P-K) + (W-X).conj (P+K)).mat =
      (W.conj P + W.conj K).mat + (W.conj P + W.conj K).mat -
      (P*X.mat*Kᴴ + K*X.mat*Pᴴ) - (P*X.mat*Kᴴ + K*X.mat*Pᴴ) := by
  simp only [mat_add, mat_sub, conj_apply_mat, Matrix.conjTranspose_add, Matrix.conjTranspose_sub]
  noncomm_ring

theorem clip {W X D : H A} (w : 0 ≤ W) (h : 0 ≤ D) (lo : 0 ≤ W+X) (hi : 0 ≤ W-X)
    (P : Matrix A A ℂ) (px : P*X.mat = D.mat) {a : ℝ} (ha : 0 < a) :
    ∃ J : H A, 0 ≤ J ∧ J ≤ D ∧ J ≤ a • W ∧ a • (D-J) ≤ W.conj P := by
  obtain ⟨J,K,j,jd,jw,e,r⟩ := split h (smul_nonneg ha.le w)
  have f : (D+a • W).mat * Kᴴ = D.mat := by
    have t := congrArg Matrix.conjTranspose e
    rwa [Matrix.conjTranspose_mul, conjTranspose_mat, conjTranspose_mat] at t
  have xp : X.mat*Pᴴ = D.mat := by
    have t := congrArg Matrix.conjTranspose px
    rwa [Matrix.conjTranspose_mul, conjTranspose_mat, conjTranspose_mat] at t
  let F := W.conj P - a • ((D+a • W).conj K)
  let G := a • D.conj K
  have half : W.conj P + W.conj (a • K) - a • ((D+a • W).conj K) -
      a • ((D+a • W).conj K) = F-G := by
    have t : W.conj (a • K) = a • (a • W.conj K) := by
      apply HermitianMat.ext
      simp only [conj_apply_mat, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
        Matrix.mul_smul, mat_smul]
    rw [t, map_add, smul_add]
    unfold F G
    rw [map_add, smul_add, show (a • W).conj K = a • W.conj K from
      HermitianMat.ext (by simp only [conj_apply_mat, mat_smul, Matrix.mul_smul, Matrix.smul_mul])]
    abel
  have equ : (W+X).conj (P-a • K) + (W-X).conj (P+a • K) = (F-G)+(F-G) := by
    apply HermitianMat.ext
    rw [square, ← half, px, Matrix.mul_assoc (a • K), Matrix.conjTranspose_smul,
      star_trivial, xp, Matrix.smul_mul, Matrix.mul_smul]
    have z : K * D.mat = D.mat * Kᴴ := by
      calc
        _ = K * (D+a • W).mat * Kᴴ := by rw [Matrix.mul_assoc, f]
        _ = _ := by rw [e]
    rw [mat_add,mat_smul] at e
    simp only [mat_add, mat_sub, mat_smul, conj_apply_mat, e, z]
    abel
  have y := add_nonneg (conj_nonneg (P-a • K) lo) (conj_nonneg (P+a • K) hi)
  rw [equ] at y
  have p : 0 ≤ F-G := by
    rw [← two_smul ℝ] at y
    have u := smul_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹) y
    rwa [inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at u
  refine ⟨J,j,jd,jw,?_⟩
  rw [r, ← sub_nonneg]
  exact (smul_nonneg ha.le (conj_nonneg K h)).trans (sub_nonneg.mp p)
#print axioms reflexive
#print axioms solve
#print axioms split
#print axioms square
#print axioms clip
end Parallel
