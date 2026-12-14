import Alarm
import Attain

/- A single choice of block width pays for all the alarm cards and
   all the retired voting notes. The two readers have different jobs. -/
noncomputable section
open Real Finset Majority Alarm
namespace Schedule
variable {n l t : ℕ} {p : Prob} {δ : ℝ}

theorem same (odd : Odd l) (tp : 0 < t) (fit : t*l ≤ n)
    (riskCap : errors p (fun _ => block odd) t ≤ 1/2-δ) :
    used (fun _ => block odd) t ≤ n * log 2 ∧
    1 + t*(l-1) ≤ n ∧ Attain.can p n t (1/2+δ) := by
  have count : ((t:ℝ)*l) ≤ n := by exact_mod_cast fit
  have room : 1 + t*(l-1) ≤ n := by
    have h := Nat.mul_sub_left_distrib t l 1
    rw [Nat.mul_one] at h
    have f := Nat.mul_le_mul_left t odd.pos
    rw [Nat.mul_one] at f
    omega
  refine ⟨?_,room,?_⟩
  · simp only [used,bill,sum_const,card_range,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right count (log_nonneg (by norm_num))
  · simp only [errors,risk,sum_const,card_range,nsmul_eq_mul] at riskCap
    obtain ⟨enc,Φ,Λ,unit,unital,ok⟩ := Attain.finite odd p tp room
    exact ⟨enc,Φ,Λ,unit,unital,le_trans (by linarith) ok⟩

theorem both (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2) (target : δ < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ l : ℕ, ∃ odd : Odd l,
      let t := n/l
      c*n/log n ≤ t ∧ used (fun _ => block odd) t ≤ n*log 2 ∧
      errors p (fun _ => block odd) t ≤ 1/2-δ ∧
      1+t*(l-1) ≤ n ∧ Attain.can p n t (1/2+δ) := by
  obtain ⟨bp,bq⟩ := base_range hp half
  have d := neg_pos.mpr (log_neg bp bq)
  have rp : 0 < rate p := by unfold rate; positivity
  let e := max 1 (-log (1/2-δ))
  obtain ⟨N,hN⟩ := exists_nat_gt (max (max (1:ℝ) (exp e)) ((2*rate p)^2))
  refine ⟨(2*rate p)⁻¹, by positivity, N, ?_⟩
  intro n hn
  obtain ⟨h,room⟩ := max_lt_iff.mp (hN.trans_le (Nat.cast_le.mpr hn))
  obtain ⟨np,lg⟩ := max_lt_iff.mp h
  have hi : e ≤ log n := by
    rw [← exp_le_exp, exp_log (show 0 < (n:ℝ) by linarith)]
    exact lg.le
  have hr : 2*rate p ≤ √(n:ℝ) := by
    exact (le_sqrt (by positivity) (by positivity)).mpr room.le
  obtain ⟨l,odd,fit,cost,time,err⟩ := blocks hp half (sub_pos.mpr target) n np
    (max_le_iff.mp hi).1 (max_le_iff.mp hi).2 hr
  have a : errors p (fun _ => block odd) (n/l) ≤ 1/2-δ := by
    simpa only [errors,risk,sum_const,card_range,nsmul_eq_mul] using err
  obtain ⟨b,r,v⟩ := same odd (Nat.div_pos fit odd.pos) cost a
  exact ⟨l,odd,le_trans (le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev];ring)) time,b,a,r,v⟩
#print axioms same
#print axioms both
end Schedule
