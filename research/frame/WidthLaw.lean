import WidthBell

/- At the same target and noise, the two problems have a common
   leading coefficient for the number of digits needed side by side. -/
noncomputable section
open Real Finset Majority PairTest Joined FairWidth WidthClock
namespace WidthLaw

def bell (p : Prob) (δ : ℝ) (t n : ℕ) :=
  ∃ a : ℕ → Alarm.Card, (∀ j < t, (a j).n = n) ∧ Alarm.errors p a t ≤ 1/2-δ

def pair (p : Prob) (δ : ℝ) (t n : ℕ) :=
  ∃ (enc : CPTPMap Safe (Wire n)) (Φ : ℕ → CPTPMap (Wire n) (Wire n))
    (Λ : CPTPMap (Wire n) Safe), 1/2+δ ≤ readout p Φ (start enc) Λ t

def center (p : ℝ) (t : ℕ) := log t / price p
def floorWidth (p δ : ℝ) (t : ℕ) :=
  center p t - (drift p * (2*√(center p t/δ)) + max 0 (log ((1/2-δ)/(δ/2)))) / price p

variable {n t : ℕ} {p : Prob} {δ : ℝ}

theorem either (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2) (dp : 0 < δ) (target : δ < 1/2)
    (np : 0 < n) (ok : bell p δ t n ∨ pair p δ t n) :
    (t:ℝ) * tax p δ n ≤ 1/2-δ := by
  rcases ok with ⟨a,h,s⟩ | ⟨enc,Φ,Λ,s⟩
  · exact WidthBell.ceiling hp half dp target np a h s
  · exact WidthClock.ceiling hp half dp np enc Φ Λ s

theorem lower (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2) (dp : 0 < δ) (target : δ < 1/2)
    (np : 0 < n) (tp : 0 < t) (ok : bell p δ t n ∨ pair p δ t n) :
    floorWidth p δ t ≤ n := by
  have b := either hp half dp target np ok
  obtain ⟨bp,bl⟩ := base_range hp half
  have pos : 0 < price p := neg_pos.mpr (log_neg bp bl)
  have dr : 0 < drift p := by
    unfold drift
    have := log_lt_log hp (show (p:ℝ) < 1-p by linarith)
    linarith
  have tt : 0 < (t:ℝ) := by exact_mod_cast tp
  have lg : 0 ≤ log t := log_nonneg (by exact_mod_cast tp)
  unfold tax at b
  have e := log_le_log (by positivity) b
  rw [log_mul tt.ne' (by positivity),log_mul (by positivity) (by positivity),log_exp] at e
  have base : log t ≤ price p*n + drift p*(2*√(n/δ)) + log ((1/2-δ)/(δ/2)) := by
    rw [log_div (by linarith) (by positivity)]
    linarith
  have a : 0 ≤ center p t := div_nonneg lg pos.le
  by_cases h : center p t < n
  · unfold floorWidth
    exact (sub_le_self _ (by positivity)).trans h.le
  · have v := sqrt_le_sqrt (div_le_div_of_nonneg_right (le_of_not_gt h) dp.le)
    have h' := mul_le_mul_of_nonneg_left v dr.le
    rw [floorWidth,center,← sub_div,div_le_iff₀ pos]
    unfold center at h'
    linarith [le_max_right 0 (log ((1/2-δ)/(δ/2)))]

theorem together (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2) (dp : 0 < δ) (target : δ < 1/2)
    (tp : 0 < t) :
    ∃ l : ℕ, Odd l ∧ (l:ℝ) < center p t - log (1/2-δ)/price p + 2 ∧
      bell p δ t l ∧ RefillRun.can p l ((t-1)*(l-1)) t (1/2+δ) ∧ pair p δ t l := by
  obtain ⟨l,o,_,hi,_,err⟩ := Length.choose hp half (sub_pos.mpr target) (by linarith) tp
  have supply : 1+t*(l-1) ≤ l+(t-1)*(l-1) := by
    have g := o.pos
    rw [Nat.sub_mul,Nat.one_mul]
    omega
  have q := RefillRun.finite o p tp le_rfl supply
  obtain ⟨enc,Φ,Λ,b,c,u,f⟩ := q
  have z : 1/2+δ ≤ readout p Φ (start enc) Λ t := le_trans (by linarith) f
  refine ⟨l,o,?_,⟨fun _ => Alarm.block o,fun _ _ => rfl,?_⟩,⟨enc,Φ,Λ,b,c,u,z⟩,enc,Φ,Λ,z⟩
  · rw [Length.need,log_div (by positivity) (by linarith),sub_div] at hi
    exact hi
  · simpa only [Alarm.errors,Alarm.risk,sum_const,card_range,nsmul_eq_mul] using err

#print axioms either
#print axioms lower
#print axioms together
end WidthLaw
