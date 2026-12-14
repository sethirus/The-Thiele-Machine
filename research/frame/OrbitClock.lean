import OrbitPiles
import TwoBudgets

noncomputable section
open Real Finset
namespace Tuesdays

/- A selected layer may have its own set of families. No assumption
   here is imposed on the commutation of any unselected layer. -/
structure Day (n : ℕ) (δ : ℝ) where
  size : ℕ
  g : (Fin size) → Packet.Family n
  C : ℝ
  cn : 0 ≤ C
  gap : δ ≤ ∑ i, (g i).u
  full : ∑ i, (g i).s = 1
  room : (∑ i, Packet.cost (g i)) ≤ C

variable {n : ℕ} {δ p : ℝ}
def loss (p : ℝ) (d : Day n δ) := ∑ i, Packet.loss p (d.g i)
def base (p δ : ℝ) := δ*exp (-(Cells.price p * (2*log 3/δ + log 2)))
def rate (p δ : ℝ) := 2*Cells.price p/δ

theorem step (hp : 0 < p) (half : p ≤ 1/2) (dp : 0 < δ) (d : Day n δ) :
    base p δ * exp (-(rate p δ * d.C)) ≤ loss p d := by
  refine le_trans (le_of_eq ?_) (Packet.layer d.g hp half dp d.cn d.gap d.full d.room)
  unfold base rate
  rw [mul_assoc,← exp_add]
  ring_nf

theorem clock {I : Type} [Fintype I] [Nonempty I] (d : I → Day n δ)
    (hp : 0 < p) (half : p ≤ 1/2) (dp : 0 < δ)
    (total : (∑ i, loss p (d i)) ≤ 1/2) :
    Fintype.card I * log (2 * base p δ * Fintype.card I) ≤
      rate p δ * ∑ i, (d i).C := by
  let t := (Fintype.card I : ℝ)
  have tp : 0 < t := by unfold t;positivity
  have ap : 0 < base p δ := by unfold base;positivity
  have e (i : I) : log (2 * base p δ * t) + 1 ≤ 2*t * loss p (d i) + rate p δ * (d i).C := by
    have h := add_one_le_exp (log (2 * base p δ * t) + -(rate p δ * (d i).C))
    rw [exp_add,exp_log (by positivity)] at h
    linarith [mul_le_mul_of_nonneg_left (step hp half dp (d i)) (by positivity : 0 ≤ 2*t)]
  have b := sum_le_sum (s := univ) fun i _ => e i
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum] at b
  unfold t at *
  linarith [mul_le_mul_of_nonneg_left total tp.le]
#print axioms step
#print axioms clock
end Tuesdays
end

noncomputable section
open Real Finset Tuesdays
namespace Fraction

def gain (p : ℝ) := 4*p*(1-p)
def factor (p δ : ℝ) := rate p δ * (log 2 / gain p)

theorem cap {I : Type} [Fintype I] {n : ℕ} {p δ c T : ℝ} (d : I → Day n δ)
    (hp : 0 < p) (half : p < 1/2) (dp : 0 < δ) (cp : 0 < c)
    (hn : 1 < (n:ℝ)) (large : -4*log (2*base p δ) ≤ log n)
    (fraction : c*T ≤ Fintype.card I)
    (total : (∑ i, loss p (d i)) ≤ 1/2)
    (room : (∑ i, (d i).C) ≤ (n+1) * (log 2/gain p)) :
    T ≤ (max 2 (8*factor p δ)/c) * n/log n := by
  have pos : 0 < gain p := by
    have h : 0 < 1-p := by linarith
    unfold gain
    positivity
  have a : 0 < base p δ := by unfold base;positivity
  have k := lt_of_lt_of_le (by positivity : 0 < 1/p) (Cells.sizes hp half.le)
  have r : 0 < rate p δ := by unfold rate;positivity
  have l : 0 < log 2 := log_pos (by norm_num)
  have f : 0 < factor p δ := by unfold factor;positivity
  have x : 0 < log n := log_pos hn
  have h : Fintype.card I * log (2*base p δ*Fintype.card I) ≤ factor p δ*(n+1) := by
    cases isEmpty_or_nonempty I with
    | inl e =>
      simp only [Fintype.card_eq_zero, Nat.cast_zero,zero_mul]
      positivity
    | inr e =>
      refine le_trans (clock d hp half.le dp total) ?_
      unfold factor
      exact le_trans (mul_le_mul_of_nonneg_left room r.le) (le_of_eq (by ring))
  have b := TwoBudgets.upper (Nat.cast_nonneg _) hn a f.le large h
  have e := (le_div_iff₀' cp).mpr (fraction.trans b)
  exact e.trans_eq (by ring)
#print axioms cap
end Fraction
end
