import AgeVotes

/- Quantify the width, the unused delivery wire, and the dividing
   line for *every* later budget, including gaps between odd lengths. -/
noncomputable section
open AgeRisk AgeShift AgeVotes Real
namespace AgeDepth
variable {q ε : ℝ}

def length (k : ℕ) := 2*((k-3)/2)+1

theorem room (k : ℕ) (ok : 3 ≤ k) :
    Odd (length k) ∧ length k+2 ≤ k ∧ k ≤ length k+3 := by
  refine ⟨⟨(k-3)/2,rfl⟩, ?_, ?_⟩ <;> unfold length <;> omega

theorem rate_pos (lo : 0 < q) (hi : q < 1) (d : ℕ) : 0 < rate q d := by
  unfold rate
  exact Finset.sum_pos (fun j _ => AgeRate.positive (by positivity)
    (AgeFlips.less lo hi j.val)) Finset.univ_nonempty

def separates (q ε : ℝ) (d k L : ℕ) :=
  ∀ (u v : ℕ → Board (length k) d) (x y : Board (length k) d),
    ε < yes q u x true L - yes q v y false L

theorem ticks (lo : 0 < q) (hi : q < 1) (cap : ε < 1) (d k : ℕ) (ok : 3 ≤ k)
    {z : ℝ} (hz : 0 ≤ z)
    (wide : 3 * rate q d - log ((1-ε)/4) < k * (rate q d - z)) :
    ∃ L : ℕ, 0 < L ∧ z < log ((L:ℝ)+1) / k ∧ separates q ε d k L := by
  let r := length k
  let a := rate q d
  let c := (1-ε)/4
  let t := c * exp (r*a)
  have cp : 0 < c := by unfold c; linarith
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have width : (k:ℝ) ≤ r+3 := by exact_mod_cast (room k ok).2.2
  have pos : 0 < a := rate_pos lo hi d
  have tp : 0 < t := mul_pos cp (exp_pos _)
  have logt : z*k < log t := by
    unfold t
    rw [log_mul cp.ne' (exp_pos _).ne', log_exp]
    change 3*a-log c < k*(a-z) at wide
    nlinarith [mul_le_mul_of_nonneg_right width pos.le]
  have one : 1 < t := (Real.log_pos_iff tp.le).mp
    (lt_of_le_of_lt (mul_nonneg hz kp.le) logt)
  let L := ⌊t⌋₊
  have floor : t < (L:ℝ)+1 := Nat.lt_floor_add_one t
  have lp : 0 < L := Nat.pos_of_ne_zero (by intro h; rw [h] at floor; norm_num at floor; linarith)
  refine ⟨L,lp,(lt_div_iff₀ kp).mpr (logt.trans (log_lt_log tp floor)),?_⟩
  intro u v x y
  apply lt_of_lt_of_le _ (distance lo hi u v x y L)
  have p : (L:ℝ)+1 < 2*t := by linarith [show (L:ℝ) ≤ t from Nat.floor_le tp.le]
  rw [exp_neg,← div_eq_mul_inv]
  have bound : 2*((L:ℝ)+1) / exp (r*a) < 1-ε := by
    rw [div_lt_iff₀ (exp_pos _)]
    change (L:ℝ)+1 < 2*((1-ε)/4 * exp (r*a)) at p
    linarith
  change ε < 1 - 2*((L:ℝ)+1)/exp (r*a)
  linarith

theorem achievable (lo : 0 < q) (hi : q < 1) (cap : ε < 1) (d : ℕ)
    {z : ℝ} (hz : 0 ≤ z) (target : z < rate q d) :
    ∃ K : ℕ, ∀ k ≥ K, Odd (length k) ∧ length k+2 ≤ k ∧ k ≤ length k+3 ∧
      ∃ L : ℕ, 0 < L ∧ z < log ((L:ℝ)+1) / k ∧ separates q ε d k L := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((3*rate q d - log ((1-ε)/4))/(rate q d-z))
  refine ⟨n+3,fun k hk => ?_⟩
  have ok : 3 ≤ k := by omega
  obtain ⟨odd,up,down⟩ := room k ok
  refine ⟨odd,up,down,ticks lo hi cap d k ok hz ?_⟩
  apply (div_lt_iff₀ (sub_pos.mpr target)).mp
  exact hn.trans_le (by exact_mod_cast (show n ≤ k by omega))

#print axioms room
#print axioms rate_pos
#print axioms ticks
#print axioms achievable
end AgeDepth
