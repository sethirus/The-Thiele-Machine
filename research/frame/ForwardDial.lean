import Crossing

/- Opposite direction of the noise comparison in spectral coordinates. -/
noncomputable section
open Real Finset Set Crossing
namespace ForwardDial
variable {ι : Type} [Fintype ι]

theorem pair {x y v : ℝ} (hx : 0 < x) (hy : 0 < y) (h : 1 < v) :
    v^2*(x-y)*(y^(v-1)-x^(v-1)) ≤ 4*(1-v)*(x^(v/2)-y^(v/2))^2 := by
  have r {a b : ℝ} (hb : 0 < b) (lt : b < a) := both hb lt (by linarith : v ≠ 0) h.ne'
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  rcases lt_trichotomy y x with k|k|k
  · nlinarith only [r hy k]
  · subst x; simp
  · nlinarith only [r hx k]

theorem total {v : ℝ} {x : ι → ℝ} {w : ι × ι → ℝ} (hx : ∀ i, 0 < x i)
    (hw : ∀ p, 0 ≤ w p) (h : 1 < v) :
    v^2*flux v x w ≤ 4*(1-v)*energy v x w := by
  rw [flux, energy, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  convert mul_le_mul_of_nonneg_left (pair (hx p.1) (hx p.2) h) (hw p) using 1 <;> ring

variable [Nonempty ι]

theorem forwards {a b : ℝ} (hab : a ≤ b) {v : ℝ → ℝ} {x : ℝ → ι → ℝ}
    (dv : ∀ t ∈ Icc a b, HasDerivAt v (-2*(1-v t)) t)
    (lt : ∀ t ∈ Icc a b, 1 < v t)
    (hx : ∀ t ∈ Icc a b, ∀ i, ContinuousAt (fun r => x r i) t)
    (hp : ∀ t ∈ Icc a b, ∀ i, 0 < x t i)
    (channel : ∀ t ∈ Ioo a b, ∃ w : ι × ι → ℝ,
      (∀ p, 0 ≤ w p) ∧
      HasDerivAt (fun r => moment (v r) (x r))
        (-2*(1-v t)*tilt (v t) (x t) + v t*flux (v t) (x t) w) t ∧
      entropy (v t) (x t) ≤ 2*energy (v t) (x t) w) :
    score (v b) (x b) ≤ score (v a) (x a) := by
  let f (t : ℝ) := score (v t) (x t)
  have good (t : ℝ) (ht : t ∈ interior (Icc a b)) :
      ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt f d t := by
    have h := interior_subset ht
    have hv := lt t h
    have pos : 0 < v t := by linarith
    rw [interior_Icc] at ht
    obtain ⟨w, hw, dm, ls⟩ := channel t ht
    have hm : 0 < moment (v t) (x t) := by unfold moment; positivity
    have e := (dm.log hm.ne').div (dv t h) pos.ne'
    refine ⟨_, ?_, e.congr_of_eventuallyEq ?_⟩
    · have q := mul_le_mul_of_nonpos_left ls (show 2*(1-v t) ≤ 0 by linarith)
      have z := total (hp t h) hw hv
      unfold entropy at q
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      apply nonpos_of_mul_nonpos_right _ hm
      field_simp
      nlinarith only [q, z]
    · filter_upwards [(dv t h).continuousAt.eventually_ne pos.ne'] with r hr
      exact if_neg hr
  have m : AntitoneOn f (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact fun t ht => (continuous_score (dv t ht).continuousAt (hx t ht) (hp t ht)).continuousWithinAt
    · intro t ht
      obtain ⟨_, _, d⟩ := good t ht
      exact d.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨_, hh, d⟩ := good t ht
      rw [d.deriv]
      exact hh
  exact m (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

#print axioms Crossing.both
#print axioms pair
#print axioms total
#print axioms forwards
end ForwardDial
