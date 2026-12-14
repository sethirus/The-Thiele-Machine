import InverseGain
import Mathlib.Analysis.Matrix.Order

/- The shifted resolvent in the Hessian proof, on the fixed real vector
   space of complex square matrices. No simultaneous eigenbasis. -/
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
namespace ShiftedGain

variable {n : Type} [Fintype n]
local notation "Mat" => Matrix n n ℂ

def pair (A B : Mat) : ℝ := (Aᴴ * B).trace.re

lemma swap (A B : Mat) : pair A B = pair B A := by
  have h := congrArg Complex.re (trace_conjTranspose (Aᴴ * B))
  simpa [pair] using h.symm

lemma rightSub (A B C : Mat) : pair A (B-C) = pair A B - pair A C := by
  simp [pair, Matrix.mul_sub]

lemma leftSub (A B C : Mat) : pair (A-B) C = pair A C - pair B C := by
  rw [swap, rightSub, swap C A, swap C B]

lemma self_pos {Z : Mat} (h : Z ≠ 0) : 0 < pair Z Z := by
  have e := Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self Z).trace_nonneg
  refine lt_of_le_of_ne e.1 ?_
  intro eq
  exact h (trace_conjTranspose_mul_self_eq_zero_iff.mp (Complex.ext eq.symm e.2.symm))

def op (s r : ℝ) (X : Mat) : Mat →ₗ[ℝ] Mat where
  toFun Z := (1-s) • (X*Z) + s • (Z*X) + r • Z
  map_add' := by
    intro A B
    simp only [Matrix.mul_add, Matrix.add_mul, smul_add]
    abel
  map_smul' := by
    intro a Z
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_add]
    rw [smul_comm (1-s) a, smul_comm s a, smul_comm r a]

def energy (s r : ℝ) (X Z : Mat) := pair Z (op s r X Z)

lemma formula (s r : ℝ) (X Z : Mat) :
    energy s r X Z = (1-s) * (Zᴴ * X * Z).trace.re +
      s * (Z * X * Zᴴ).trace.re + r * pair Z Z := by
  have e : (Zᴴ * (Z * X)).trace = (Z * X * Zᴴ).trace := trace_mul_comm _ _
  simp only [energy, pair, op, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_add,
    Matrix.mul_smul, trace_add, trace_smul, Complex.add_re, Complex.smul_re,
    smul_eq_mul, e, Matrix.mul_assoc]

lemma symmetric (s r : ℝ) {X : Mat} (hX : X.PosSemidef) (A B : Mat) :
    pair A (op s r X B) = pair B (op s r X A) := by
  rw [swap A]
  have e : (X * (Bᴴ * A)).trace = (Bᴴ * (A * X)).trace := by
    rw [trace_mul_comm, Matrix.mul_assoc]
  simp only [pair, op, LinearMap.coe_mk, AddHom.coe_mk, conjTranspose_add,
    conjTranspose_smul, star_trivial, conjTranspose_mul, hX.isHermitian.eq,
    Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul,
    trace_add, trace_smul, e, Matrix.mul_assoc]

lemma lower {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (r : ℝ)
    {X : Mat} (hX : X.PosSemidef) (Z : Mat) :
    r * pair Z Z ≤ energy s r X Z := by
  rw [formula]
  exact le_add_of_nonneg_left (add_nonneg
    (mul_nonneg (sub_nonneg.mpr h1)
      (Complex.nonneg_iff.mp (hX.conjTranspose_mul_mul_same Z).trace_nonneg).1)
    (mul_nonneg h0 (Complex.nonneg_iff.mp (hX.mul_mul_conjTranspose_same Z).trace_nonneg).1))

theorem unique {s r : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hr : 0 < r)
    {X : Mat} (hX : X.PosSemidef) : Function.Injective (op s r X) := by
  intro A B e
  by_contra ne
  have h := (mul_pos hr (self_pos (sub_ne_zero.mpr ne))).trans_le (lower h0 h1 r hX (A-B))
  simp [energy, map_sub, e, pair] at h

theorem onto {s r : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hr : 0 < r)
    {X : Mat} (hX : X.PosSemidef) : Function.Surjective (op s r X) :=
  LinearMap.surjective_of_injective (unique h0 h1 hr hX)

lemma inc {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (r : ℝ)
    {X Y : Mat} (e : X ≤ Y) (Z : Mat) : energy s r X Z ≤ energy s r Y Z := by
  have p := lower h0 h1 r (Matrix.le_iff.mp e) Z
  simp only [formula, Matrix.mul_sub, Matrix.sub_mul, trace_sub, Complex.sub_re] at p ⊢
  linarith

lemma mix (s r a b : ℝ) (h : a+b=1) (X Y Z : Mat) :
    energy s r (a • X + b • Y) Z = a * energy s r X Z + b * energy s r Y Z := by
  simp only [formula, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    trace_smul, trace_add, Complex.add_re, Complex.smul_re, smul_eq_mul]
  linear_combination -r * pair Z Z * h

lemma square {s r : ℝ} {X : Mat} (hX : X.PosSemidef) (Z U T : Mat)
    (e : op s r X U = T) :
    energy s r X (Z-U) = energy s r X Z - 2 * pair T Z + pair T U := by
  simp only [energy, map_sub, rightSub, leftSub]
  rw [symmetric s r hX U Z, e, swap Z T, swap U T]
  ring

def domain (n : Type) := {X : Matrix n n ℂ | X.PosSemidef}

omit [Fintype n] in
theorem convex : Convex ℝ (domain n) := by
  intro X hX Y hY a b ha hb _
  exact ((show X.PosSemidef from hX).smul ha).add ((show Y.PosSemidef from hY).smul hb)

variable {s r : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hr : 0 < r)
include h0 h1 hr in
theorem solution (T : Mat) : ∃ sol : Mat → Mat, ∀ X ∈ domain n, op s r X (sol X) = T := by
  classical
  exact ⟨fun X => if hx : X.PosSemidef then (onto h0 h1 hr hx T).choose else 0,
    fun X hx => by
      simp only [dif_pos (show X.PosSemidef from hx)]
      exact (onto h0 h1 hr hx T).choose_spec⟩

include h0 h1 hr in
theorem comparison (T : Mat) (sol : Mat → Mat) (ok : ∀ X ∈ domain n, op s r X (sol X) = T) :
    MonotoneOn (fun X => -pair T (sol X)) (domain n) ∧
    ConcaveOn ℝ (domain n) (fun X => -pair T (sol X)) := by
  let F : InverseGain.Form (domain n) Mat := {
    Q := energy s r
    pairing := pair T
    solve := sol
    pos := fun X hx Z => by
      apply le_trans _ (lower h0 h1 r hx Z)
      exact mul_nonneg hr.le
        (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self Z).trace_nonneg).1
    inc := fun _ _ _ _ e Z => inc h0 h1 r e Z
    blend := fun X _ Y _ a b _ _ h Z => mix s r a b h X Y Z
    expand := fun X hx Z => square hx Z (sol X) T (ok X hx)
    zero := fun _ _ => by simp [energy, pair]
  }
  exact ⟨InverseGain.order F, InverseGain.bend convex F⟩

include h0 h1 hr in
theorem shifted (T : Mat) :
    ∃ sol : Mat → Mat, (∀ X ∈ domain n, op s r X (sol X) = T) ∧
      MonotoneOn (fun X => -pair T (sol X)) (domain n) ∧
      ConcaveOn ℝ (domain n) (fun X => -pair T (sol X)) := by
  obtain ⟨sol, ok⟩ := solution h0 h1 hr T
  exact ⟨sol, ok, comparison h0 h1 hr T sol ok⟩

#print axioms formula
#print axioms symmetric
#print axioms lower
#print axioms unique
#print axioms onto
#print axioms inc
#print axioms mix
#print axioms square
#print axioms solution
#print axioms comparison
#print axioms shifted
end ShiftedGain
