import WidthTest
import Length

/- Leading coefficient for live width with unbounded resets.
   Count each layer on the full partial transpose. -/
noncomputable section
open Real Finset PairTest Joined WidthTest FairWidth Spill SealedMemory
namespace WidthClock

def tax (p δ : ℝ) (n : ℕ) :=
  δ/2 * exp (-(n:ℝ)*price p - drift p * (2*√(n/δ)))

variable {n t : ℕ} {p : Prob} {δ : ℝ}

theorem step (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2) (dp : 0 < δ) (np : 0 < n)
    (enc : CPTPMap Safe (Wire n)) (Φ : ℕ → CPTPMap (Wire n) (Wire n))
    (Λ : CPTPMap (Wire n) Safe) (ok : 1/2+δ ≤ readout p Φ (start enc) Λ t)
    (j : ℕ) (hj : j < t) :
    tax p δ n ≤ mass p Φ (start enc) j - mass p Φ (start enc) (j+1) := by
  let x := run p Φ (start enc) j
  let P := test ((layer n p).act (pt x))
  obtain ⟨u,v⟩ := effects ((layer n p).act (pt x))
  have limit := bound x P u v (at_most (p := p) Φ enc j)
  have reach := (stays p Φ (start enc) Λ hj.le ok).trans (hit x P u)
  have h := middle hp half dp np (prize x P) limit reach
  rw [pay, show P = test ((layer n p).act (pt x)) from rfl,negative,
    ← sub_eq_add_neg] at h
  refine h.trans (sub_le_sub_left ?_ _)
  rw [mass,run_succ,layer,channel,joint_noise]
  exact local_loss _ _

theorem ceiling (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2) (dp : 0 < δ) (np : 0 < n)
    (enc : CPTPMap Safe (Wire n)) (Φ : ℕ → CPTPMap (Wire n) (Wire n))
    (Λ : CPTPMap (Wire n) Safe) (ok : 1/2+δ ≤ readout p Φ (start enc) Λ t) :
    (t:ℝ)*tax p δ n ≤ 1/2-δ := by
  have e := sum_le_sum (s := range t) (fun j hj => step hp half dp np enc Φ Λ ok j (mem_range.mp hj))
  rw [sum_const,card_range,nsmul_eq_mul,sum_range_sub'] at e
  exact e.trans (sub_le_sub (at_most Φ enc _) (stays p Φ (start enc) Λ le_rfl ok))

theorem clock (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2) (dp : 0 < δ) (target : δ < 1/2)
    (np : 0 < n) (tp : 0 < t)
    (enc : CPTPMap Safe (Wire n)) (Φ : ℕ → CPTPMap (Wire n) (Wire n))
    (Λ : CPTPMap (Wire n) Safe) (ok : 1/2+δ ≤ readout p Φ (start enc) Λ t) :
    log t ≤ price p*n + drift p*(2*√(n/δ)) + log ((1/2-δ)/(δ/2)) := by
  have pos : 0 < (t:ℝ) := by exact_mod_cast tp
  have a := ceiling hp half dp np enc Φ Λ ok
  unfold tax at a
  have b := log_le_log (by positivity) a
  rw [log_mul pos.ne' (by positivity),log_mul (by positivity) (by positivity),log_exp] at b
  rw [log_div (by linarith) (by positivity)]
  linarith

#print axioms step
#print axioms ceiling
#print axioms clock
end WidthClock
