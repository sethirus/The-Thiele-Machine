import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open Real Finset Set
namespace Crossing
variable {ι : Type} [Fintype ι] [Nonempty ι]

def moment (v : ℝ) (x : ι → ℝ) : ℝ :=
  (∑ i, exp (v * log (x i))) / Fintype.card ι

def score (v : ℝ) (x : ι → ℝ) : ℝ :=
  if v = 0 then (∑ i, log (x i)) / Fintype.card ι else log (moment v x) / v

def adjusted (v : ℝ) (x : ι → ℝ) : ℝ :=
  (∑ i, log (x i) * dslope exp 0 (v * log (x i))) / Fintype.card ι

theorem score_formula (v : ℝ) (x : ι → ℝ) :
    score v x = dslope log 1 (moment v x) * adjusted v x := by
  have card : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  by_cases h : v = 0
  · subst v
    simp [score, moment, adjusted, card, dslope_same, Real.deriv_log, Real.deriv_exp]
  have hv : v * adjusted v x = moment v x - 1 := by
    have e (i : ι) : v * (log (x i) * dslope exp 0 (v * log (x i))) =
        exp (v * log (x i)) - 1 := by
      simpa [mul_assoc] using sub_smul_dslope exp 0 (v * log (x i))
    rw [adjusted, mul_div_assoc', Finset.mul_sum]
    simp_rw [e]
    simp [moment, Finset.sum_sub_distrib, sub_div, card]
  rw [score, if_neg h, div_eq_iff h, mul_assoc, mul_comm (adjusted v x), hv]
  simpa [mul_comm] using (sub_smul_dslope log 1 (moment v x)).symm

theorem continuous_score {v : ℝ → ℝ} {x : ℝ → ι → ℝ} {t : ℝ}
    (hv : ContinuousAt v t) (hx : ∀ i, ContinuousAt (fun r => x r i) t)
    (hp : ∀ i, 0 < x t i) :
    ContinuousAt (fun r => score (v r) (x r)) t := by
  have card : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have hlog (i) := (hx i).log (hp i).ne'
  have hc (i) := hv.mul (hlog i)
  have hm : ContinuousAt (fun r => moment (v r) (x r)) t := by
    unfold moment
    refine ContinuousAt.div ?_ continuousAt_const card
    exact tendsto_finset_sum _ (fun i _ => Real.continuous_exp.continuousAt.comp (hc i))
  have hs : ContinuousAt (dslope log 1) (moment (v t) (x t)) := by
    by_cases h : moment (v t) (x t) = 1
    · rw [h, continuousAt_dslope_same]
      exact differentiableAt_log one_ne_zero
    rw [continuousAt_dslope_of_ne h]
    apply Real.continuousAt_log
    unfold moment
    positivity
  have he (a : ℝ) : ContinuousAt (dslope exp 0) a := by
    by_cases h : a = 0
    · rw [h, continuousAt_dslope_same]
      exact differentiableAt_exp
    rw [continuousAt_dslope_of_ne h]
    exact Real.continuous_exp.continuousAt
  simp_rw [score_formula]
  refine (hs.comp (f := fun r => moment (v r) (x r)) hm).mul ?_
  unfold adjusted
  refine ContinuousAt.div ?_ continuousAt_const card
  exact tendsto_finset_sum _ (fun i _ => (hlog i).mul ((he _).comp (f := fun r => v r * log (x r i)) (hc i)))

theorem through_zero {a b : ℝ} (hab : a ≤ b) {v : ℝ → ℝ} {x : ℝ → ι → ℝ}
    (hv : ∀ t ∈ Icc a b, ContinuousAt v t)
    (hx : ∀ t ∈ Icc a b, ∀ i, ContinuousAt (fun r => x r i) t)
    (hp : ∀ t ∈ Icc a b, ∀ i, 0 < x t i)
    (one : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, v s = 0 → v t = 0 → s = t)
    (hd : ∀ t ∈ Ioo a b, v t ≠ 0 →
      ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt (fun r => score (v r) (x r)) d t) :
    score (v a) (x a) ≤ score (v b) (x b) := by
  let f (r : ℝ) := score (v r) (x r)
  have step (l r : ℝ) (al : a ≤ l) (lr : l ≤ r) (rb : r ≤ b)
      (nz : ∀ t ∈ Ioo l r, v t ≠ 0) : f l ≤ f r := by
    have good (t) (ht : t ∈ interior (Icc l r)) := by
      rw [interior_Icc] at ht
      exact hd t ⟨al.trans_lt ht.1, ht.2.trans_le rb⟩ (nz t ht)
    have mono : MonotoneOn f (Icc l r) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc l r)
      · intro t ht
        have h : t ∈ Icc a b := ⟨al.trans ht.1, ht.2.trans rb⟩
        exact (continuous_score (hv t h) (hx t h) (hp t h)).continuousWithinAt
      · intro t ht
        obtain ⟨_, _, h⟩ := good t ht
        exact h.differentiableAt.differentiableWithinAt
      · intro t ht
        obtain ⟨_, hh, h⟩ := good t ht
        exact h.deriv.symm ▸ hh
    exact mono (left_mem_Icc.mpr lr) (right_mem_Icc.mpr lr) lr
  by_cases e : ∃ t ∈ Ioo a b, v t = 0
  · obtain ⟨t, ht, eq⟩ := e
    exact (step a t le_rfl ht.1.le ht.2.le (fun s hs es =>
      hs.2.ne (one s ⟨hs.1, hs.2.trans ht.2⟩ t ht es eq))).trans
      (step t b ht.1.le ht.2.le le_rfl (fun s hs es =>
        hs.1.ne (one t ht s ⟨ht.1.trans hs.1, hs.2⟩ eq es)))
  exact step a b le_rfl hab le_rfl fun t ht h => e ⟨t, ht, h⟩


/- The derivative is a square. Evaluating the primitive at both
   endpoints avoids any assumption about the sign of v. -/
def primitive (v c z : ℝ) :=
  -(z^(v-1)) / (1-v) - (4*c/v)*z^(v/2) + c^2*z

theorem square_off_one {v z : ℝ} (hv : v ≠ 0) (hl : v ≠ 1) (hz : 0 < z) (c : ℝ) :
    HasDerivAt (primitive v c) ((z^(v/2-1) - c)^2) z := by
  have d (a : ℝ) := Real.hasDerivAt_rpow_const (x := z) (p := a) (Or.inl hz.ne')
  have e := (((d (v-1)).neg.div_const (1-v)).sub
    ((d (v/2)).const_mul (4*c/v))).add ((hasDerivAt_id' z).const_mul (c^2))
  convert e using 1
  rw [show v-1-1 = (v/2-1)+(v/2-1) by ring, Real.rpow_add hz]
  have h := sub_ne_zero.mpr (Ne.symm hl)
  field_simp
  ring

theorem square {v z : ℝ} (hv : v ≠ 0) (hl : v < 1) (hz : 0 < z) (c : ℝ) :
    HasDerivAt (primitive v c) ((z^(v/2-1) - c)^2) z :=
  square_off_one hv hl.ne hz c

theorem both {x y v : ℝ} (hy : 0 < y) (h : y < x) (hv : v ≠ 0) (hl : v ≠ 1) :
    4*(1-v)^2*(x^(v/2)-y^(v/2))^2 ≤ (1-v)*v^2*(x-y)*(y^(v-1)-x^(v-1)) := by
  let c := 2*(x^(v/2)-y^(v/2))/(v*(x-y))
  have m : MonotoneOn (primitive v c) (Icc y x) := by
    have d (z) (hz : z ∈ Icc y x) := square_off_one hv hl (hy.trans_le hz.1) c
    apply monotoneOn_of_deriv_nonneg (convex_Icc y x)
    · exact fun z hz => (d z hz).continuousAt.continuousWithinAt
    · exact fun z hz => (d z (interior_subset hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [(d z (interior_subset hz)).deriv]
      exact sq_nonneg _
  have a := sub_nonneg.mpr (m (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h.le)
  have dx := sub_pos.mpr h
  have dv := sub_ne_zero.mpr (Ne.symm hl)
  have b := mul_nonneg (show 0 ≤ (1-v)^2*v^2*(x-y) by positivity) a
  apply sub_nonneg.mp
  convert b using 1
  unfold primitive c
  field_simp
  ring

theorem ordered {x y v : ℝ} (hy : 0 < y) (h : y < x) (hv : v ≠ 0) (hl : v < 1) :
    4*(1-v)*(x^(v/2)-y^(v/2))^2 ≤ v^2*(x-y)*(y^(v-1)-x^(v-1)) := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hl)
  convert both hy h hv hl.ne using 1 <;> ring

theorem pair {x y v : ℝ} (hx : 0 < x) (hy : 0 < y) (hv : v ≠ 0) (hl : v < 1) :
    4*(1-v)*(x^(v/2)-y^(v/2))^2 ≤ v^2*(x-y)*(y^(v-1)-x^(v-1)) := by
  rcases lt_trichotomy y x with h | h | h
  · exact ordered hy h hv hl
  · subst x; simp
  · convert ordered hx h hv hl using 1 <;> ring


/- One weight includes the factor 1/(2N) from the trace and the
   Pauli average. Only nonnegativity is needed after symmetrization. -/
def energy (v : ℝ) (x : ι → ℝ) (w : ι × ι → ℝ) :=
  ∑ p : ι × ι, w p * (x p.1 ^ (v/2) - x p.2 ^ (v/2))^2

def flux (v : ℝ) (x : ι → ℝ) (w : ι × ι → ℝ) :=
  ∑ p : ι × ι, w p * ((x p.1 - x p.2) * (x p.2 ^ (v-1) - x p.1 ^ (v-1)))

omit [Nonempty ι] in
theorem sum_pairs {v : ℝ} {x : ι → ℝ} {w : ι × ι → ℝ} (hx : ∀ i, 0 < x i)
    (hw : ∀ p, 0 ≤ w p) (hv : v ≠ 0) (hl : v < 1) :
    4*(1-v)*energy v x w ≤ v^2*flux v x w := by
  rw [energy, flux, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  convert mul_le_mul_of_nonneg_left (pair (hx p.1) (hx p.2) hv hl) (hw p) using 1 <;> ring

def tilt (v : ℝ) (x : ι → ℝ) :=
  (∑ i, exp (v * log (x i)) * log (x i)) / Fintype.card ι

def entropy (v : ℝ) (x : ι → ℝ) :=
  v * tilt v x - moment v x * log (moment v x)

theorem slope {t : ℝ} {v : ℝ → ℝ} {x : ℝ → ι → ℝ} {w : ι × ι → ℝ}
    (hx : ∀ i, 0 < x t i) (hw : ∀ p, 0 ≤ w p) (hv : v t ≠ 0) (hl : v t < 1)
    (dv : HasDerivAt v (-2*(1-v t)) t)
    (dm : HasDerivAt (fun r => moment (v r) (x r))
      (-2*(1-v t)*tilt (v t) (x t) + v t*flux (v t) (x t) w) t)
    (ls : entropy (v t) (x t) ≤ 2*energy (v t) (x t) w) :
    ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt (fun r => score (v r) (x r)) d t := by
  have hm : 0 < moment (v t) (x t) := by unfold moment; positivity
  have e := ((dm.log hm.ne').div dv hv)
  refine ⟨_, ?_, e.congr_of_eventuallyEq ?_⟩
  · have a := (mul_le_mul_of_nonneg_left ls (show 0 ≤ 2*(1-v t) by linarith))
    have b := sum_pairs hx hw hv hl
    unfold entropy at a
    apply div_nonneg _ (sq_nonneg _)
    apply nonneg_of_mul_nonneg_left _ hm
    field_simp
    nlinarith only [a, b]
  · filter_upwards [dv.continuousAt.eventually_ne hv] with r hr
    exact if_neg hr

theorem backwards {a b : ℝ} (hab : a ≤ b) {v : ℝ → ℝ} {x : ℝ → ι → ℝ}
    (dv : ∀ t ∈ Icc a b, HasDerivAt v (-2*(1-v t)) t)
    (lt : ∀ t ∈ Icc a b, v t < 1)
    (hx : ∀ t ∈ Icc a b, ∀ i, ContinuousAt (fun r => x r i) t)
    (hp : ∀ t ∈ Icc a b, ∀ i, 0 < x t i)
    (channel : ∀ t ∈ Ioo a b, v t ≠ 0 → ∃ w : ι × ι → ℝ,
      (∀ p, 0 ≤ w p) ∧
      HasDerivAt (fun r => moment (v r) (x r))
        (-2*(1-v t)*tilt (v t) (x t) + v t*flux (v t) (x t) w) t ∧
      entropy (v t) (x t) ≤ 2*energy (v t) (x t) w) :
    score (v a) (x a) ≤ score (v b) (x b) := by
  have strict : StrictAntiOn v (Icc a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc a b)
    · exact fun t ht => (dv t ht).continuousAt.continuousWithinAt
    · intro t ht
      have h := interior_subset ht
      rw [(dv t h).deriv]
      linarith [lt t h]
  apply through_zero hab (fun t ht => (dv t ht).continuousAt) hx hp
  · intro s hs t ht h k
    exact strict.injOn (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) (h.trans k.symm)
  · intro t ht hn
    have h := Ioo_subset_Icc_self ht
    obtain ⟨_, hw, dm, ls⟩ := channel t ht hn
    exact slope (hp t h) hw hn (lt t h) (dv t h) dm ls

#print axioms score_formula
#print axioms continuous_score
#print axioms through_zero
#print axioms square
#print axioms ordered
#print axioms pair
#print axioms sum_pairs
#print axioms slope
#print axioms backwards
end Crossing
