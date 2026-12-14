import DropLast

/- The least false alarm chance over all card preparations and
   readers. At the critical likelihood either tie decision has
   the same cost. Use a fixed ignored bit to make detection exact. -/
noncomputable section
open Majority Finset Real FairWidth DropLast MaskCap
namespace CardExact
variable {n l : ℕ} {i : Option (Fin n)} {p : Prob}

theorem half (odd : Odd l) : Majority.failure (1/2) l = 1/2 := by
  have h := Rivals.fair_read odd Mask.fair
  rw [← show (Mask.fair : ℝ) = 1/2 from rfl,← Alarm.risk odd]
  change Watch.chance (Rivals.reader odd) (Mask.noisy Mask.fair (Rivals.zeros l)) = _
  simpa only [Watch.chance,Mask.blank] using h

def ask (l : ℕ) (i : Option (Fin n)) (m : Word n) : Prob :=
  if wins l i m then 1 else 0

theorem ring (h : applies l i) (p : Prob) :
    Watch.chance (ask l i) (Mask.noisy p (Rivals.zeros n)) = Majority.failure p l := by
  rw [Watch.chance,← value h]
  apply sum_congr rfl
  intro m _
  rw [Rivals.from_zeros,ask]
  split <;> simp

def card (h : applies l i) : Alarm.Card where
  n := n
  start := Rivals.zeros n
  ask := ask l i
  detects := by
    have e := ring h Mask.fair
    rw [show (Mask.fair:ℝ)=1/2 from rfl, half h.1] at e
    simpa only [Watch.chance,Mask.blank] using e.ge

def scale (p : ℝ) (n : ℕ) := exp (-(n:ℝ)*price p)

theorem row (hp : 0 < (p:ℝ)) (lt : (p:ℝ) < 1/2) (h : applies l i) (m : Word n) :
    min (weight p m) (scale p n * weight (1/2) m) =
      (if wins l i m then weight p m else 0) +
      scale p n * (weight (1/2) m - if wins l i m then weight (1/2) m else 0) := by
  have d : 0 < drift p := by
    have e := log_lt_log hp (show (p:ℝ) < 1-p by linarith)
    unfold drift
    linarith
  have w : 0 ≤ weight (1/2) m := by rw [fair]; positivity
  by_cases g : wins l i m
  · have e : 0 ≤ excess m := by
      rw [excess, sub_nonneg]
      exact_mod_cast (sides h m).1 g
    have u : weight p m ≤ scale p n * weight (1/2) m := by
      rw [likelihood hp lt, mul_comm (scale _ _),scale]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (sub_le_self _ (mul_nonneg d.le e))) w
    rw [min_eq_left u,if_pos g,if_pos g]; ring
  · have e : excess m ≤ 0 := by
      rw [excess,sub_nonpos]
      exact_mod_cast (sides h m).2 g
    have u : scale p n * weight (1/2) m ≤ weight p m := by
      rw [likelihood hp lt,mul_comm (scale _ _),scale]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (by linarith [mul_nonpos_of_nonneg_of_nonpos d.le e])) w
    rw [min_eq_right u,if_neg g,if_neg g]; ring

theorem priceTag (hp : 0 < (p:ℝ)) (lt : (p:ℝ) < 1/2) (h : applies l i) :
    common p (scale p n) n - scale p n / 2 = Majority.failure p l := by
  rw [common,sum_congr rfl (fun m _ => row hp lt h m),
    sum_add_distrib, ← mul_sum,sum_sub_distrib, Mask.total,value h,value h,half h.1]
  ring

theorem minimum (hp : 0 < (p:ℝ)) (lt : (p:ℝ) < 1/2) (h : applies l i)
    (a : Alarm.Card) (width : a.n = n) :
    Majority.failure p l ≤ Alarm.falseAlarm p a := by
  rw [← priceTag hp lt h]
  have k := MaskCap.card (p := p) (show 0 ≤ scale p n from (exp_pos _).le) a
  rwa [width] at k

#print axioms half
#print axioms ring
#print axioms row
#print axioms priceTag
#print axioms minimum
end CardExact
