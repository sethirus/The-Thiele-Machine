import SignalLoss

/- The loss and smoothing inequalities for the common noisy step.
   The preceding delivery supplies its own upper bound on squared
   size. It need not be charged again in the noise layer. -/
noncomputable section
open Matrix Real WireNoise SignalSize ShiftedGain ReservoirLimit
open scoped MatrixOrder ComplexOrder
namespace SignalStep

def charge (ε p B : ℝ) := ε * (2:ℝ)^(-1/p) * (ε/2)^(2*B)

lemma scalar {ε d p B w g : ℝ} (a : 0 < ε) (b : ε ≤ d) (c : 0 ≤ B)
    (pos : 0 < g) (cap : g ≤ (2/d)^2 * exp w) :
    charge ε p B * exp (-B*w) ≤ d * ((1/2 : ℝ)^(1/p) * g^(-B)) := by
  have dp := a.trans_le b
  have h : g ≤ (2/ε)^2 * exp w := cap.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num) a b) 2)
    (exp_pos _).le)
  have e : ((2/ε)^2 * exp w)^(-B) = (ε/2)^(2*B) * exp (-B*w) := by
    rw [mul_rpow (by positivity) (exp_pos _).le, Real.rpow_neg (by positivity : 0 ≤ (2/ε)^2),
        ← Real.inv_rpow (by positivity : 0 ≤ (2/ε)^2), ← inv_pow, inv_div,
        ← Real.rpow_natCast_mul (by positivity : 0 ≤ ε/2), Real.rpow_def_of_pos (exp_pos w),
        log_exp, mul_comm w]
    norm_num
  have t := Real.rpow_le_rpow_of_nonpos pos h (neg_nonpos.mpr c)
  rw [e] at t
  have r : (1/2 : ℝ)^(1/p) = (2:ℝ)^(-1/p) := by
    rw [one_div, Real.inv_rpow (by norm_num), neg_div, Real.rpow_neg (by norm_num)]
  rw [r]
  unfold charge
  calc
    _ = ε * ((2:ℝ)^(-1/p) * ((ε/2)^(2*B) * exp (-B*w))) := by ring
    _ ≤ _ := mul_le_mul b (mul_le_mul_of_nonneg_left t (by positivity))
      (by positivity) dp.le

theorem second (k : ℕ) {X : Table k} (x : X.IsHermitian) (tr : avg X = 0)
    {ε p r q w : ℝ} (a : 0 < ε) (b : ε ≤ amt X) (cap : sqr X ≤ exp w)
    (hp : 0 < p) (sp : p < 1) (hr : 0 < r) (sr : r < 1) (hq : 0 < q) (sq : q ≤ 1)
    (le : q^2 ≤ (1-p)*(1-r)) :
    charge ε p ((1-r)/r) * exp (-((1-r)/r)*w) ≤ amt X - amt (noise k q X) := by
  obtain ⟨G,_,m,u,e⟩ := SignalLoss.actualError k x tr (a.trans_le b) hp sp hr sr hq sq le
  have nz : G ≠ 0 := by
    intro z
    rw [z] at m
    simp [avg, pair] at m
  have g : 0 < sqr G := div_pos (self_pos nz) (by positivity)
  exact (scalar a b (div_nonneg (sub_nonneg.mpr sr.le) hr.le) g
    (u.trans (mul_le_mul_of_nonneg_left cap (sq_nonneg _)))).trans e

theorem both (k : ℕ) {X : Table k} (x : X.IsHermitian) (tr : avg X = 0)
    {ε p q w : ℝ} (a : 0 < ε) (b : ε ≤ amt X) (m : amt X ≤ 1)
    (cap : sqr X ≤ exp w) (live : 0 < sqr (noise k q X))
    (lo : 0 < q) (hi : q < 1) (pos : 0 < p) (limit : p < 1-q^2) :
    let r := other q p
    let B := (1-r)/r
    log (sqr (noise k q X)) ≤ theta q * w ∧
    charge ε p B * exp (-B*w) ≤ amt X - amt (noise k q X) := by
  obtain ⟨_,sp,hr,sr,l,_⟩ := admissible lo hi pos limit
  have nz : X ≠ 0 := by
    intro e
    rw [e, ((WashProduct.laws (actual k)).2 q).zero] at live
    simp [sqr, pair] at live
  have f := SignalSize.first k x m lo hi live
  have bound := log_le_log (show 0 < sqr X from div_pos (self_pos nz) (by positivity)) cap
  rw [log_exp] at bound
  exact ⟨f.trans (mul_le_mul_of_nonneg_left bound (by unfold theta; positivity)),
    second k x tr a b cap pos sp hr sr lo hi.le l.le⟩

end SignalStep
#print axioms SignalStep.scalar
#print axioms SignalStep.second
#print axioms SignalStep.both
