import TraceSecant

/- Follow an ordered entry by watching a continuous, clipped ruler.
   If that entry crosses a threshold, entries on the other side
   cannot make up the lost amount. No separation of tied entries. -/
noncomputable section
open Matrix Set Filter Topology AxesGain CornerAxes
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace SortedTrace
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

omit [DecidableEq n] in
theorem lower {x : ℝ → n → ℝ} {t : ℝ}
    (order : ∀ r i j, x t i < x t j → x r i ≤ x r j)
    (sums : ∀ f : ℝ → ℝ, Continuous f → ContinuousAt (fun r => ∑ j, f (x r j)) t)
    (i : n) (b : ℝ) (lt : b < x t i) : ∀ᶠ r in 𝓝 t, b < x r i := by
  classical
  let a := x t i - b
  have ha : 0 < a := sub_pos.mpr lt
  let f (y : ℝ) := max 0 (min a (y-b))
  have c := sums f (by unfold f; fun_prop)
  filter_upwards [c.eventually (lt_mem_nhds (sub_lt_self _ ha))] with r hr
  change (∑ j, f (x t j)) - a < ∑ j, f (x r j) at hr
  by_contra! e
  have h : ∑ j, (f (x r j) + if j = i then a else 0) ≤ ∑ j, f (x t j) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases k : j = i
    · subst j
      have z : f (x r i) = 0 := max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr e))
      have w : f (x t i) = a := by simp [f, a, sub_nonneg.mpr lt.le]
      simp [z,w]
    rw [if_neg k, add_zero]
    by_cases l : x t j < x t i
    · exact max_le (le_max_left _ _) ((min_le_right _ _).trans
        ((sub_nonpos.mpr ((order r j i l).trans e)).trans (le_max_left _ _)))
    · have z : a ≤ x t j - b := sub_le_sub_right (not_lt.mp l) b
      exact max_le_max le_rfl ((min_le_left _ _).trans (le_min le_rfl z))
  rw [Finset.sum_add_distrib] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  linarith

omit [DecidableEq n] in
theorem follow {x : ℝ → n → ℝ} {t : ℝ}
    (order : ∀ r i j, x t i < x t j → x r i ≤ x r j)
    (sums : ∀ f : ℝ → ℝ, Continuous f → ContinuousAt (fun r => ∑ j, f (x r j)) t)
    (i : n) : ContinuousAt (fun r => x r i) t := by
  apply tendsto_order.mpr
  refine ⟨lower order sums i, fun b hb => ?_⟩
  have h := lower (x := fun r j => -x r j) (t := t)
    (fun r j k lt => neg_le_neg (order r k j (neg_lt_neg_iff.mp lt)))
    (fun f hf => sums (fun y => f (-y)) (hf.comp continuous_neg)) i (-b) (neg_lt_neg hb)
  exact h.mono fun _ e => neg_lt_neg_iff.mp e

open Classical in
def values (X : Mat) : n → ℝ :=
  if h : X.PosDef then h.isHermitian.eigenvalues else fun _ => 0

theorem order (X Y : Mat) (i j : n) (h : values X i < values X j) :
    values Y i ≤ values Y j := by
  by_cases hx : X.PosDef
  · by_cases hy : Y.PosDef
    · simp only [values, dif_pos hx, dif_pos hy, Matrix.IsHermitian.eigenvalues] at h ⊢
      exact hy.isHermitian.eigenvalues₀_antitone
        (le_of_not_ge fun e => h.not_ge (hx.isHermitian.eigenvalues₀_antitone e))
    · simp [values, hy]
  · simp [values, hx] at h

theorem continuous {X : ℝ → Mat} {t : ℝ} (c : ContinuousAt X t)
    (pos : ∀ᶠ r in 𝓝 t, Matrix.PosDef (X r)) (i : n) :
    ContinuousAt (fun r => values (X r) i) t := by
  refine follow (x := fun r => values (X r)) (fun r => order (X t) (X r)) ?_ i
  intro f hf
  have tr : Continuous (fun M : Mat => M.trace.re) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  have k : ContinuousAt (fun r => cfc f (X r)) t :=
    (TraceSecant.limit hf.continuousOn (X t) pos.self_of_nhds).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨c,pos⟩)
  apply (tr.continuousAt.comp k).congr
  filter_upwards [pos] with r h
  change (cfc f (X r)).trace.re = _
  rw [← trace_axes (basis h), TraceTotal.rotate h.isHermitian _ (show
    axes (basis h) (X r) = diagR h.isHermitian.eigenvalues from AxesGain.spectrum h),
    diagR, trace_diagonal, Complex.re_sum]
  simp only [values, dif_pos h, Function.comp_apply, Complex.ofReal_re]

end SortedTrace
#print axioms SortedTrace.lower
#print axioms SortedTrace.follow
#print axioms SortedTrace.order
#print axioms SortedTrace.continuous
