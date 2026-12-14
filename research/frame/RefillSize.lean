import RefillRun
import Length

/- Both directions with the same noise, target and schedule model.
   The constants and starting time precede both resource budgets. -/
noncomputable section
open Real Majority PairTest Joined
namespace RefillSize

variable {p : Prob} {δ : ℝ} {n r t l : ℕ}

def fits (c : ℝ) (n r t : ℕ) : Prop :=
  c * log t ≤ (n:ℝ) ∧ c * t * log t ≤ (n:ℝ)+r

theorem need (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2) (dp : 0 < δ)
    (tp : 0 < t) (large : -2 * log (2*A δ (Uniform.K p)) ≤ log t)
    (ok : RefillRun.can p n r t (1/2+δ)) :
    fits (1/(2*Joined.slope p δ (Uniform.K p))) (n+1) r t := by
  obtain ⟨enc,Φ,Λ,bill,valid,limit,score⟩ := ok
  have bound := Delivery.bills p Φ enc Λ hp half dp tp score bill
    (RefillRun.count p enc Φ bill valid)
  let K := Uniform.K p
  have kp : 0 < K := (Uniform.ranges hp half).2.2.2.2
  have lp : 0 < 1-(1-2*(p:ℝ))^2 := by nlinarith
  have sp : 0 < Joined.slope p δ K := by
    unfold Joined.slope B
    have logp : 0 < log 2 := log_pos (by norm_num)
    positivity
  have tp' : 0 < (t:ℝ) := by exact_mod_cast tp
  have ap : 0 < 2*A δ K := by unfold A; positivity
  have low : log t ≤ 2*log (2*A δ K*t) := by
    rw [log_mul ap.ne' tp'.ne']
    change -2 * log (2*A δ K) ≤ log t at large
    linarith
  have b := mul_le_mul_of_nonneg_left (min_le_left
    ((t:ℝ)*(n+1)) ((n:ℝ)+1+(∑ j ∈ Finset.range t, bill j : ℕ))) sp.le
  have a := mul_le_mul_of_nonneg_left (min_le_right
    ((t:ℝ)*(n+1)) ((n:ℝ)+1+(∑ j ∈ Finset.range t, bill j : ℕ))) sp.le
  have right := (bound.trans a).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (Nat.cast_le.mpr limit) _) sp.le)
  have left := bound.trans b
  rw [mul_left_comm] at left
  have first := le_of_mul_le_mul_left left tp'
  unfold fits
  rw [Nat.cast_succ,div_mul_eq_mul_div,div_le_iff₀ (by positivity),
    div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  constructor
  · linarith
  · linarith [mul_le_mul_of_nonneg_left low tp'.le]

theorem enough (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2) (dp : 0 < δ) (target : δ < 1/2)
    (tp : 0 < t) (large : 1 ≤ log t) (slack : -log (1/2-δ) ≤ log t)
    (fit : fits (rate p) n r t) :
    RefillRun.can p n r t (1/2+δ) := by
  have pos := sub_pos.mpr target
  obtain ⟨l,odd,_,hi,_,err⟩ := Length.choose hp half pos (by linarith) tp
  obtain ⟨bp,bl⟩ := base_range hp half
  have d : 0 < -log (base p) := neg_pos.mpr (log_neg bp bl)
  have tp' : 0 < (t:ℝ) := by exact_mod_cast tp
  have cap : (l:ℝ) ≤ rate p * log t := by
    have e := div_le_div_of_nonneg_right
      (show log t - log (1/2-δ) ≤ 2*log t by linarith) d.le
    rw [Length.need,log_div tp'.ne' pos.ne'] at hi
    rw [rate,add_mul,div_mul_eq_mul_div]
    linarith
  have live : l ≤ n := by exact_mod_cast cap.trans fit.1
  have total : t*l ≤ n+r := by
    have h := mul_le_mul_of_nonneg_left cap tp'.le
    rw [← mul_assoc,mul_comm (t:ℝ) (rate p)] at h
    exact_mod_cast h.trans fit.2
  have supply : 1+t*(l-1) ≤ n+r := by
    rw [Nat.mul_sub_left_distrib,Nat.mul_one]
    have h := Nat.mul_le_mul_left t odd.pos
    rw [Nat.mul_one] at h
    omega
  obtain ⟨enc,Φ,Λ,b,c,u,f⟩ := RefillRun.finite odd p tp live supply
  exact ⟨enc,Φ,Λ,b,c,u,le_trans (by linarith) f⟩

theorem order (p : Prob) {δ : ℝ} (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2)
    (dp : 0 < δ) (target : δ < 1/2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ T : ℕ, ∀ t ≥ T, ∀ n r : ℕ,
      (RefillRun.can p n r t (1/2+δ) → fits c (n+1) r t) ∧
      (fits C n r t → RefillRun.can p n r t (1/2+δ)) := by
  let K := Uniform.K p
  have kp : 0 < K := (Uniform.ranges hp half).2.2.2.2
  have lp : 0 < 1-(1-2*(p:ℝ))^2 := by nlinarith
  have sp : 0 < Joined.slope p δ K := by
    unfold Joined.slope B
    have logp : 0 < log 2 := log_pos (by norm_num)
    positivity
  obtain ⟨bp,bl⟩ := base_range hp half
  have d := neg_pos.mpr (log_neg bp bl)
  have rp : 0 < rate p := by unfold rate; positivity
  let e := max (max 1 (-log (1/2-δ))) (-2*log (2*A δ K))
  obtain ⟨T,h⟩ := exists_nat_gt (exp e)
  refine ⟨1/(2*Joined.slope p δ K),rate p,by positivity,rp,T,?_⟩
  intro t ht n r
  have g := h.trans_le (Nat.cast_le.mpr ht)
  have tp' := lt_trans (exp_pos _) g
  have tp : 0 < t := by exact_mod_cast tp'
  have u : e ≤ log t := by rw [← exp_le_exp,exp_log tp']; exact g.le
  obtain ⟨l,k⟩ := max_le_iff.mp u
  obtain ⟨a,b⟩ := max_le_iff.mp l
  exact ⟨need hp half dp tp k,enough hp half dp target tp a b⟩

#print axioms need
#print axioms enough
#print axioms order
end RefillSize
