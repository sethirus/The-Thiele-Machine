import MatrixLogGain

/- The exact expression in the display after "What changes when we
   put the corners back?". Identifying it with the trace derivative
   is a separate analytic step. -/
noncomputable section
open Matrix ShiftedGain AxesGain MatrixLogGain intervalIntegral
open scoped ComplexOrder MatrixOrder
namespace HessianGain
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

def term (T : Mat) (s : ℝ) (X : Mat) := 6 * pair T T + 4 * logForm T s X

def average (T X : Mat) := ∫ s in (0:ℝ)..1, term T s X

omit [DecidableEq n] [Fintype n] in
lemma scalar (x : n → ℝ) (hx : ∀ i, 0 < x i) (p : n × n) :
    ContinuousOn (fun s => 6 + 4 * Real.log (bend s x p)) (Set.Icc 0 1) := by
  apply continuousOn_const.add
  apply continuousOn_const.mul
  exact ContinuousOn.log (by unfold bend; fun_prop)
    fun s hs => (positive hs.1 hs.2 x hx p).ne'

theorem entries (T : Mat) {X : Mat} (hx : X.PosDef) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    term T s X = ∑ p, weight (axes (basis hx) T) p *
        (6 + 4 * Real.log (bend s hx.1.eigenvalues p)) := by
  unfold term
  rw [MatrixLogGain.eigenvalues T hs.1 hs.2 hx, ← preserve (basis hx) T T, ← mass]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma continuous (T : Mat) {X : Mat} (hx : X.PosDef) :
    ContinuousOn (fun s => term T s X) (Set.Icc (0:ℝ) 1) := by
  refine ContinuousOn.congr ?_ (fun s hs => entries T hx hs)
  exact continuousOn_finset_sum _ fun p _ =>
    continuousOn_const.mul (scalar _ hx.eigenvalues_pos p)

theorem formula (T : Mat) {X : Mat} (hx : X.PosDef) :
    average T X = ∑ p, weight (axes (basis hx) T) p *
        ∫ s in (0:ℝ)..1, 6 + 4 * Real.log (bend s hx.1.eigenvalues p) := by
  let f := fun p s => weight (axes (basis hx) T) p *
    (6 + 4 * Real.log (bend s hx.1.eigenvalues p))
  have e : average T X = ∫ s in (0:ℝ)..1, ∑ p, f p s := by
    apply integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    exact fun s hs => entries T hx hs
  rw [e, integral_finset_sum (f := f) (fun i _ =>
    ((scalar _ hx.eigenvalues_pos i).intervalIntegrable_of_Icc zero_le_one).const_mul _)]
  exact Finset.sum_congr rfl fun i _ => by unfold f; rw [integral_const_mul]

theorem comparison (T : Mat) :
    MonotoneOn (average T) (D n) ∧ ConcaveOn ℝ (D n) (average T) := by
  have hI : ∀ X ∈ D n, IntervalIntegrable (fun s => term T s X) MeasureTheory.volume 0 1 :=
    fun _ hx => (continuous T hx).intervalIntegrable_of_Icc zero_le_one
  constructor
  · intro X hx Y hy le
    apply integral_mono_on zero_le_one (hI _ hx) (hI _ hy)
    intro s hs
    unfold term
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      ((MatrixLogGain.comparison T hs.1 hs.2).1 hx hy le) (by norm_num)) _
  refine ⟨MatrixLogGain.convex, ?_⟩
  intro X hx Y hy a b ha hb one
  have hm := MatrixLogGain.convex hx hy ha hb one
  simp only [smul_eq_mul, average]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hI _ hx).const_mul a) ((hI _ hy).const_mul b)]
  apply integral_mono_on zero_le_one
    (((hI _ hx).const_mul a).add ((hI _ hy).const_mul b)) (hI _ hm)
  intro s hs
  have m := (MatrixLogGain.comparison T hs.1 hs.2).2.2 hx hy ha hb one
  simp only [smul_eq_mul, term] at m ⊢
  linarith only [m, congrArg (fun z : ℝ => z * pair T T) one]

#print axioms entries
#print axioms continuous
#print axioms formula
#print axioms comparison
end HessianGain
