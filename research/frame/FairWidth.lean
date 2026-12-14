import Majority
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/- Likelihood on the middle of a fair string. The test can have
   fractional values and can be chosen separately on each tick. -/
noncomputable section
open Finset Real Majority
namespace FairWidth

variable {n : ℕ} {p δ : ℝ}

def excess (s : Word n) : ℝ := 2*s.card - (n:ℝ)
def drift (p : ℝ) := (log (1-p)-log p)/2
def price (p : ℝ) := -log (base p)

theorem square (u : Word n) :
    (∑ s ∈ u.powerset, (2*(s.card:ℝ)-u.card)^2) = (2:ℝ)^u.card * u.card := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    rw [sum_powerset_insert hi, ← sum_add_distrib,card_insert_of_notMem hi]
    have e : ∀ s ∈ u.powerset,
        (2*(s.card:ℝ)-↑(u.card+1))^2+(2*((insert i s).card:ℝ)-↑(u.card+1))^2 =
        2*(2*(s.card:ℝ)-u.card)^2 + 2 := by
      intro s hs
      rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hs) hi)]
      push_cast
      ring
    rw [sum_congr rfl e,sum_add_distrib,← mul_sum,ih,sum_const,card_powerset,pow_succ,nsmul_eq_mul]
    push_cast
    ring

theorem fair (s : Word n) : weight (1/2) s = (2:ℝ)⁻¹^n := by
  have h := card_le_univ s
  rw [Fintype.card_fin] at h
  unfold weight
  rw [show (1:ℝ)-1/2=1/2 by norm_num,← pow_add,Nat.add_sub_of_le h,one_div]

theorem variance (n : ℕ) :
    (∑ s ∈ (univ : Word n).powerset, weight (1/2) s * excess s ^ 2) = (n:ℝ) := by
  have h := square (univ : Word n)
  rw [card_univ,Fintype.card_fin] at h
  simp_rw [fair,excess,← mul_sum,h,inv_pow,← mul_assoc,inv_mul_cancel₀ (by positivity : (2:ℝ)^n ≠ 0),one_mul]

theorem likelihood (hp : 0 < p) (half : p < 1/2) (s : Word n) :
    weight p s = weight (1/2) s * exp (-(n:ℝ)*price p - drift p * excess s) := by
  have q : 0 < 1-p := by linarith
  have h := card_le_univ s
  rw [Fintype.card_fin] at h
  rw [fair,weight,price,base,drift,excess]
  apply log_injOn_pos (by rw [Set.mem_Ioi]; positivity) (by rw [Set.mem_Ioi]; positivity)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_sub h,
      log_mul (by positivity) (by positivity),log_pow,log_inv,log_exp,
      log_mul (by positivity) (by positivity),log_sqrt (by positivity),log_mul hp.ne' q.ne']
  ring

theorem middle (hp : 0 < p) (half : p < 1/2) (dp : 0 < δ) (np : 0 < n)
    (f : Word n → ℝ) (ok : ∀ s, 0 ≤ f s ∧ f s ≤ 2)
    (hit : δ ≤ ∑ s ∈ (univ : Word n).powerset, weight (1/2) s * f s) :
    δ/2 * exp (-(n:ℝ)*price p - drift p * (2*√(n/δ))) ≤
      ∑ s ∈ (univ : Word n).powerset, weight p s * f s := by
  let h := 2*√(n/δ)
  let g := exp (-(n:ℝ)*price p - drift p*h)
  let c := δ/(2*n)
  have nr : 0 < (n:ℝ) := by exact_mod_cast np
  have cp : 0 < c := by unfold c; positivity
  have gp : 0 < g := exp_pos _
  have sp : 0 < drift p := by unfold drift; have := log_lt_log hp (show p < 1-p by linarith); linarith
  have cover (s : Word n) :
      g*(weight (1/2) s * f s - c*(weight (1/2) s * excess s^2)) ≤ weight p s * f s := by
    have u : 0 < weight (1/2) s := by rw [fair]; positivity
    rw [likelihood hp half]
    rcases le_or_gt (excess s) h with lo|hi
    · have b : g ≤ exp (-(n:ℝ)*price p - drift p * excess s) :=
        exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_left lo sp.le) _)
      calc
        _ ≤ g*(weight (1/2) s * f s) := mul_le_mul_of_nonneg_left
          (sub_le_self _ (by positivity)) gp.le
        _ = weight (1/2) s * g * f s := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b u.le) (ok s).1
    · have h0 : 0 < h := by unfold h; positivity
      have eq : c*h^2 = 2 := by
        unfold c h
        rw [mul_pow,sq_sqrt (by positivity)]
        field_simp
      have a : f s ≤ c*excess s^2 := (ok s).2.trans eq.ge |>.trans
        (mul_le_mul_of_nonneg_left (by nlinarith) cp.le)
      have b := mul_le_mul_of_nonneg_left a u.le
      apply le_trans (b := 0)
      · exact mul_nonpos_of_nonneg_of_nonpos gp.le (sub_nonpos.mpr (by linarith))
      · exact mul_nonneg (by positivity) (ok s).1
  have h1 := sum_le_sum (s := (univ : Word n).powerset) (fun s _ => cover s)
  rw [← mul_sum,sum_sub_distrib,← mul_sum,variance] at h1
  have eq : c*n = δ/2 := by unfold c; field_simp
  rw [mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith) gp.le) h1

#print axioms square
#print axioms fair
#print axioms variance
#print axioms likelihood
#print axioms middle
end FairWidth
