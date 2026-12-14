import AxesGain
import LogGain

/- Evaluate each matrix in its own eigenbasis. Compare the resulting
   numbers in a common space using the shifted equation. -/
noncomputable section
open Matrix ShiftedGain AxesGain intervalIntegral
open scoped ComplexOrder MatrixOrder
namespace MatrixLogGain

variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

def D (n : Type) := {X : Matrix n n ℂ | X.PosDef}

omit [DecidableEq n] [Fintype n] in
lemma convex : Convex ℝ (D n) := by
  intro X hX Y hY a b ha hb e
  change X.PosDef at hX
  change Y.PosDef at hY
  change (a • X + b • Y).PosDef
  rcases ha.eq_or_lt with h|h
  · subst a
    rw [zero_add] at e
    rw [zero_smul, zero_add, e, one_smul]
    exact hY
  exact (hX.smul h).add_posSemidef (hY.posSemidef.smul hb)

def kernel (T : Mat) (s t : ℝ) (X : Mat) : ℝ := by
  classical
  exact if hX : X.PosDef then LogGain.total (weight (axes (basis hX) T))
    (bend s hX.1.eigenvalues) t else 0

def logForm (T : Mat) (s : ℝ) (X : Mat) := ∫ t in (0:ℝ)..1, kernel T s t X

lemma integrable (T : Mat) {s : ℝ} (h : 0 ≤ s) (k : s ≤ 1) {X : Mat} (hX : X.PosDef) :
    IntervalIntegrable (fun t => kernel T s t X) MeasureTheory.volume 0 1 := by
  simp only [kernel, dif_pos hX]
  exact LogGain.integrable _ _ (positive h k _ hX.eigenvalues_pos)

theorem eigenvalues (T : Mat) {s : ℝ} (h : 0 ≤ s) (k : s ≤ 1) {X : Mat} (hX : X.PosDef) :
    logForm T s X =
      ∑ p, weight (axes (basis hX) T) p * Real.log (bend s hX.1.eigenvalues p) := by
  simp only [logForm, kernel, dif_pos hX]
  exact LogGain.integrate _ _ (positive h k _ hX.eigenvalues_pos)

theorem common (T : Mat) {s : ℝ} (h : 0 ≤ s) (k : s ≤ 1)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) {X Z : Mat} (hX : X.PosDef)
    (e : op s ((1-t)/t) X Z = T) :
    t^2 * kernel T s t X = t * pair T T - pair T Z := by
  simp only [kernel, dif_pos hX]
  rw [LogGain.expand _ _ (positive h k _ hX.eigenvalues_pos) t ht, mass, preserve,
    evaluate hX h k (div_pos (sub_pos.mpr ht.2) ht.1) T Z e]

theorem pointwise (T : Mat) {s : ℝ} (h : 0 ≤ s) (k : s ≤ 1)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    MonotoneOn (kernel T s t) (D n) ∧ ConcaveOn ℝ (D n) (kernel T s t) := by
  obtain ⟨sol, ok, inc, mix⟩ := shifted h k (div_pos (sub_pos.mpr ht.2) ht.1) T
  have pos := pow_pos ht.1 2
  have sub : D n ⊆ domain n := fun X hx => (show X.PosDef from hx).posSemidef
  have eq : ∀ X ∈ D n, t^2 * kernel T s t X = t * pair T T - pair T (sol X) :=
    fun X hx => common T h k ht hx (ok X (sub hx))
  constructor
  · intro X hx Y hy le
    apply le_of_mul_le_mul_left _ pos
    rw [eq X hx, eq Y hy, sub_eq_add_neg, sub_eq_add_neg]
    exact add_le_add_right (inc (sub hx) (sub hy) le) _
  refine ⟨convex, ?_⟩
  intro X hx Y hy a b ha hb one
  have m := mix.2 (sub hx) (sub hy) ha hb one
  simp only [smul_eq_mul] at m ⊢
  apply le_of_mul_le_mul_left _ pos
  rw [mul_add, mul_left_comm _ a, mul_left_comm _ b, eq X hx, eq Y hy,
    eq _ (convex hx hy ha hb one)]
  linarith only [m, congrArg (fun z : ℝ => z * (t * pair T T)) one]

theorem comparison (T : Mat) {s : ℝ} (h : 0 ≤ s) (k : s ≤ 1) :
    MonotoneOn (logForm T s) (D n) ∧ ConcaveOn ℝ (D n) (logForm T s) := by
  constructor
  · intro X hx Y hy le
    exact integral_mono_on_of_le_Ioo zero_le_one
      (integrable T h k hx) (integrable T h k hy) fun t ht =>
      (pointwise T h k ht).1 hx hy le
  refine ⟨convex, ?_⟩
  intro X hx Y hy a b ha hb one
  have iq := integral_mono_on_of_le_Ioo zero_le_one
    (((integrable T h k hx).const_mul a).add ((integrable T h k hy).const_mul b))
    (integrable T h k (convex hx hy ha hb one)) (fun t ht =>
      (pointwise T h k ht).2.2 hx hy ha hb one)
  rw [integral_add ((integrable T h k hx).const_mul a) ((integrable T h k hy).const_mul b),
    integral_const_mul, integral_const_mul] at iq
  exact iq

#print axioms integrable
#print axioms eigenvalues
#print axioms common
#print axioms pointwise
#print axioms comparison
end MatrixLogGain
