import QuantumInfo.ForMathlib.HermitianMat.LogExp
import Mathlib.Tactic.NoncommRing

/- Pair the two inverse expansions. The linear terms cancel before any trace is taken. -/
noncomputable section
open scoped Matrix ComplexOrder
open HermitianMat
namespace Bend
abbrev H (A : Type*) := HermitianMat A ℂ
variable {A : Type*} [Fintype A] [DecidableEq A]

theorem expand {M D : H A} (m : M.mat.PosDef) (d : D.mat.PosDef) :
    D⁻¹ = M⁻¹ - (D-M).conj M⁻¹.mat +
      D⁻¹.conj (M⁻¹.mat*(D-M).mat) := by
  have hM := isUnit_iff_ne_zero.mpr m.det_pos.ne'
  have hD := isUnit_iff_ne_zero.mpr d.det_pos.ne'
  have p := Matrix.nonsing_inv_mul _ hM
  have q := Matrix.mul_nonsing_inv _ hM
  have s := Matrix.nonsing_inv_mul _ hD
  have t := Matrix.mul_nonsing_inv _ hD
  apply HermitianMat.ext
  simp only [mat_add,mat_sub,conj_apply_mat,Matrix.conjTranspose_mul,conjTranspose_mat,mat_inv,
    Matrix.conjTranspose_nonsing_inv,Matrix.conjTranspose_sub]
  noncomm_ring [p,q,s,t]
  rw [← Matrix.mul_assoc,s,Matrix.one_mul]
  simp

theorem duo {M : H A} (m : M.mat.PosDef) (V : H A) (z : ℝ)
    (p : (M+z • V).mat.PosDef) (q : (M-z • V).mat.PosDef) :
    (M+z • V)⁻¹ + (M-z • V)⁻¹ - (M⁻¹ + M⁻¹) =
      z^2 • (((M+z • V)⁻¹ + (M-z • V)⁻¹).conj (M⁻¹.mat*V.mat)) := by
  have scale (W : H A) : W.conj (M⁻¹.mat*(z • V).mat) =
      z^2 • W.conj (M⁻¹.mat*V.mat) := by
    apply HermitianMat.ext
    simp only [conj_apply_mat,mat_smul,Matrix.mul_smul,Matrix.conjTranspose_smul,
      star_trivial,Matrix.smul_mul,smul_smul,pow_two]
  have neg (W : H A) : W.conj (M⁻¹.mat*(-(z • V)).mat) =
      W.conj (M⁻¹.mat*(z • V).mat) := by
    apply HermitianMat.ext
    simp only [conj_apply_mat,mat_neg,Matrix.mul_neg,Matrix.conjTranspose_neg,Matrix.neg_mul,neg_neg]
  have a := expand m p
  have b := expand m q
  rw [add_sub_cancel_left,scale] at a
  rw [sub_right_comm,sub_self,zero_sub,neg,scale,map_neg] at b
  rw [map_add, smul_add]
  linear_combination (norm := module) a + b

theorem even {M V : H A} (p : (M+V).mat.PosDef) (q : (M-V).mat.PosDef)
    {z : ℝ} (lo : 0 ≤ z) (hi : z ≤ 1) :
    (M+z • V).mat.PosDef ∧ (M-z • V).mat.PosDef ∧
    (M+z • V)⁻¹ + (M-z • V)⁻¹ ≤ (M+V)⁻¹ + (M-V)⁻¹ := by
  let a := (1+z)/2
  let b := (1-z)/2
  have ha : 0 ≤ a := by unfold a; linarith
  have hb : 0 ≤ b := by unfold b; linarith
  have h : a+b=1 := by unfold a b; ring
  have x : a • (M+V) + b • (M-V) = M+z • V := by unfold a b; module
  have y : b • (M+V) + a • (M-V) = M-z • V := by unfold a b; module
  rw [← x, ← y]
  refine ⟨Matrix.PosDef.Convex p q ha hb h, Matrix.PosDef.Convex p q hb ha (by linarith), ?_⟩
  exact (add_le_add (inv_convex p q ha hb h) (inv_convex p q hb ha (by linarith))).trans_eq
    (by unfold a b; module)

theorem scale {M V : H A} (p : (M+V).mat.PosDef) (q : (M-V).mat.PosDef)
    {z : ℝ} (lo : 0 ≤ z) (hi : z ≤ 1) :
    (M+z • V)⁻¹ + (M-z • V)⁻¹ - (M⁻¹+M⁻¹) ≤
      z^2 • ((M+V)⁻¹+(M-V)⁻¹-(M⁻¹+M⁻¹)) := by
  have m : M.mat.PosDef := by simpa using (even p q (le_refl (0:ℝ)) zero_le_one).1
  obtain ⟨f,g,h⟩ := even p q lo hi
  have one := duo m V 1 (by simpa) (by simpa)
  simp only [one_smul,_root_.one_pow] at one
  rw [duo m V z f g,one]
  exact smul_le_smul_of_nonneg_left (conj_mono h) (sq_nonneg z)

#print axioms scale
end Bend
