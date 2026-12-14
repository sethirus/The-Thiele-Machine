import ShiftedGain
import Mathlib.Analysis.Matrix.PosDef

/- Work in eigenvector axes only to evaluate one quadratic form. The
   comparisons across different matrices stay in the original axes. -/
noncomputable section
open Matrix ShiftedGain
open scoped ComplexOrder MatrixOrder
namespace AxesGain
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

def axes (U : unitary Mat) := (Unitary.conjStarAlgAut ℂ Mat U).symm

lemma trace_axes (U : unitary Mat) (X : Mat) : (axes U X).trace = X.trace := by
  rw [axes, Unitary.conjStarAlgAut_symm_apply, trace_mul_cycle,
    U.property.2, Matrix.one_mul]

lemma preserve (U : unitary Mat) (A B : Mat) :
    pair (axes U A) (axes U B) = pair A B := by
  simp only [pair, ← Matrix.star_eq_conjTranspose, ← map_star, ← map_mul, trace_axes]

lemma scale (U : unitary Mat) (x : ℝ) (X : Mat) :
    axes U (x • X) = x • axes U X := by
  simp only [axes, Unitary.conjStarAlgAut_symm_apply, Matrix.smul_mul, Matrix.mul_smul]

lemma transport (U : unitary Mat) (s r : ℝ) (X Z : Mat) :
    axes U (op s r X Z) = op s r (axes U X) (axes U Z) := by
  simp only [op, LinearMap.coe_mk, AddHom.coe_mk, map_add, scale, map_mul]

def bend (s : ℝ) (x : n → ℝ) (p : n × n) := (1-s) * x p.1 + s * x p.2

omit [DecidableEq n] [Fintype n] in
theorem positive {s : ℝ} (h : 0 ≤ s) (k : s ≤ 1) (x : n → ℝ)
    (hx : ∀ i, 0 < x i) (p : n × n) : 0 < bend s x p := by
  unfold bend
  rcases h.eq_or_lt with e|e
  · subst s; simpa using hx p.1
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr k) (hx _).le) (mul_pos e (hx _))

lemma entry (s r : ℝ) (x : n → ℝ) (Z : Mat) (i j : n) :
    op s r (diagonal (fun k => (x k : ℂ))) Z i j = (bend s x (i,j) + r : ℝ) • Z i j := by
  simp only [op, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply, Matrix.smul_apply,
    diagonal_mul, mul_diagonal, bend, add_smul, SemigroupAction.mul_smul]
  simp only [Complex.real_smul]
  ring

def weight (A : Mat) (p : n × n) := Complex.normSq (A p.1 p.2)

omit [DecidableEq n] in
lemma split (A B : Mat) :
    pair A B = ∑ p : n × n, (star (A p.1 p.2) * B p.1 p.2).re := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [pair, trace, Matrix.mul_apply, Complex.re_sum]

omit [DecidableEq n] in
lemma mass (A : Mat) : ∑ i, weight A i = pair A A := by
  rw [split]
  simp [weight, Complex.normSq_apply, Complex.mul_re]

def basis {X : Mat} (hX : X.PosDef) := hX.isHermitian.eigenvectorUnitary

lemma spectrum {X : Mat} (hX : X.PosDef) :
    axes (basis hX) X = diagonal (fun k => (hX.isHermitian.eigenvalues k : ℂ)) := by
  have h := congrArg (axes (basis hX)) hX.isHermitian.spectral_theorem
  unfold axes basis at h ⊢
  rw [StarAlgEquiv.symm_apply_apply] at h
  exact h

lemma coordinate (a b : ℂ) (d : ℝ) (h : 0 < d) (e : a = d • b) :
    (star a * b).re = Complex.normSq a / d := by
  subst a
  rw [eq_div_iff h.ne']
  simp only [Complex.real_smul, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem evaluate {X : Mat} (hX : X.PosDef) {s r : ℝ}
    (h : 0 ≤ s) (k : s ≤ 1) (hr : 0 < r) (T Z : Mat) (e : op s r X Z = T) :
    pair T Z = ∑ p, weight (axes (basis hX) T) p / (bend s hX.1.eigenvalues p + r) := by
  have eq := congrArg (axes (basis hX)) e
  rw [transport, spectrum hX] at eq
  rw [← preserve (basis hX) T Z, split]
  refine Finset.sum_congr rfl fun p _ => coordinate _ _ _
    (add_pos (positive h k _ hX.eigenvalues_pos p) hr) ?_
  have el := congrArg (fun A : Mat => A p.1 p.2) eq
  dsimp only at el
  rw [entry] at el
  exact el.symm

#print axioms preserve
#print axioms transport
#print axioms positive
#print axioms entry
#print axioms mass
#print axioms spectrum
#print axioms evaluate
end AxesGain
