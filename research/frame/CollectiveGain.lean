import CollectiveRank
import CollectiveScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open Real Filter CollectiveRank CollectiveScale
open scoped Topology
namespace CollectiveGain

/- Blank wires on the port number k-3. The remaining three carry
   the letter and the complement flag. -/
def gain (B : ℝ) (k : ℕ) :=
  2 * (((k:ℝ)-3)*log 2 - (log 3 + 2*log k) - 4 - (B+2)^4)

def ranked (n k : ℕ) (y z : ℝ) :=
  ∃ h i u : ℕ, h ≤ n ∧ i ≤ n ∧ √n*y = n-2*h ∧ √n*z = n-2*i ∧
    located n h u ∧ located n i (u / 2^(k-3))

variable {B y z : ℝ} {k n : ℕ}

theorem scale (B : ℝ) :
    Tendsto (fun k : ℕ => gain B k / k) atTop (𝓝 (2*log 2)) := by
  have l : Tendsto (fun k : ℕ => log k / (k:ℝ)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one, Function.comp_def] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  let C := 2*(3*log 2 + log 3 + 4 + (B+2)^4)
  have u : Tendsto (fun k : ℕ => C / k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := ((tendsto_const_nhds (x := 2*log 2)).sub u).sub (l.const_mul 4)
  rw [mul_zero,sub_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  unfold C gain
  field_simp
  ring

theorem square (hb : 0 < B) (hk : 3 ≤ k) (wide : k^2 ≤ n) (tight : n ≤ k^2+1)
    (big : B+2 < √(k:ℝ)) (hy : 0 ≤ y) (hz : 0 ≤ z) (cut : z ≤ cap B k)
    (rank : ranked n k y z) : y^2 + gain B k ≤ z^2 := by
  have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have kn : (k:ℝ) ≤ √n := by
    rw [Real.le_sqrt kp.le (by positivity)]
    exact_mod_cast wide
  have sp := kp.trans_le kn
  have np : 0 < n := by nlinarith
  have nk : 1 ≤ √(k:ℝ) := by linarith
  have sn : √(n:ℝ)^2 = n := sq_sqrt (by positivity)
  have sk : √(k:ℝ)^2 = k := sq_sqrt kp.le
  have below : z+2/√n ≤ (B+2)*√k := by
    have v : 2/√n ≤ 2 := (div_le_iff₀ sp).mpr (by nlinarith)
    unfold cap at cut
    linarith
  have small : z+2/√n < √n :=
    below.trans_lt ((mul_lt_mul_of_pos_right big (by positivity : 0 < √(k:ℝ))).trans_le
      (by nlinarith))
  obtain ⟨h,i,u,hh,hi,old,new,first,last⟩ := rank
  cases i with
  | zero =>
    norm_num at new
    have e : z = √n := mul_left_cancel₀ sp.ne' (by nlinarith)
    linarith [show 0 < 2/√(n:ℝ) by positivity]
  | succ i =>
    let t := z+2/√n
    have tp : 0 ≤ t := by unfold t; positivity
    have eq : √n*t = n-2*i := by
      rw [Nat.cast_succ] at new
      unfold t
      rw [mul_add,mul_div_cancel₀ _ sp.ne']
      linarith
    have center : n*(t/√n) = n-2*(i:ℝ) := by
      rw [← eq,← mul_div_assoc,div_eq_iff sp.ne']
      rw [mul_right_comm,← pow_two,sn,mul_comm]
    have val := CollectiveRank.compare np hh (by omega : i ≤ n) hy old first
      (k := k-3) rfl last (div_nonneg tp sp.le) ((div_lt_one sp).mpr small) center
    rw [Nat.cast_sub hk,Nat.cast_ofNat] at val
    have logs : log ((n:ℝ)+1) ≤ log 3 + 2*log k := by
      have w : (n:ℝ) ≤ (k:ℝ)^2+1 := by exact_mod_cast tight
      rw [← show log ((k:ℝ)^2) = 2*log k by simp [log_pow],
        ← log_mul (by norm_num) (by positivity)]
      exact log_le_log (by positivity) (by nlinarith [show (3:ℝ) ≤ k by exact_mod_cast hk])
    have firstTerm : (n:ℝ)*((t/√n)^2/2) ≤ z^2/2+4 := by
      rw [div_pow,sn]
      have p : t^2/2 ≤ z^2/2+4 := by
        have h1 : z/√n ≤ 1 := (div_le_one sp).mpr (by linarith [show 0 < 2/√(n:ℝ) by positivity])
        have h2 : (1:ℝ)/√n ≤ 1 := (div_le_one sp).mpr (by nlinarith)
        have e : t^2/2 = z^2/2+2*(z/√n)+2*(1/√n)^2 := by unfold t; ring
        nlinarith [show 0 ≤ 1/√(n:ℝ) by positivity]
      field_simp
      linarith
    have fourth : n*(t/√n)^4 ≤ (B+2)^4 := by
      have w := pow_le_pow_left₀ tp below 4
      rw [mul_pow,show √(k:ℝ)^4 = (k:ℝ)^2 by rw [show 4=2*2 by rfl,pow_mul,sk]] at w
      rw [div_pow,show √(n:ℝ)^4 = (n:ℝ)^2 by rw [show 4=2*2 by rfl,pow_mul,sn]]
      field_simp
      rw [mul_comm (n:ℝ)]
      exact w.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast wide) (by positivity))
    unfold gain
    linarith

end CollectiveGain
#print axioms CollectiveGain.scale
#print axioms CollectiveGain.square
