import ReadPrice

/- At the last noise layer use the two-test inequality. For every
   earlier layer propagate a positive power of the state forward. -/
noncomputable section
open Matrix Finset Real WireGauge SignalChain WireNoise ReadAllowance ShiftedGain SignalDelivery
open scoped MatrixOrder ComplexOrder
namespace ReadPair

-- Index zero is the delivery immediately before the last noise layer.
def exponent (q p : ℝ) (j : ℕ) := 1-(q^2)^(j+1)/(1-p)

theorem rangePower {q p : ℝ} (lo : 0 < q) (_hi : q < 1)
    (pp : 0 < p) (cap : p < 1-q^2) (j : ℕ) :
    0 < exponent q p j ∧ exponent q p j < 1 ∧
    (1-exponent q p j)/exponent q p j = (q^2)^(j+1)/(1-p-(q^2)^(j+1)) := by
  have t : (q^2)^(j+1) ≤ q^2 := by
    simpa using pow_le_pow_of_le_one (sq_nonneg q) (show q^2 ≤ 1 by nlinarith)
      (show 1 ≤ j+1 by omega)
  have a : 0 < 1-p := by linarith [sq_nonneg q]
  have b : 0 < 1-p-(q^2)^(j+1) := by linarith
  unfold exponent
  refine ⟨sub_pos.mpr ((div_lt_iff₀ a).mpr (by linarith)),sub_lt_self _ (by positivity),?_⟩
  rw [sub_sub_cancel,one_sub_div a.ne',div_div_div_cancel_right₀ a.ne']

theorem advance {q p : ℝ} (lo : 0 < q) (j : ℕ) :
    1-(1-exponent q p (j+1))/q^2 = exponent q p j := by
  unfold exponent
  rw [sub_sub_cancel,pow_succ,div_right_comm,mul_div_cancel_right₀ _ (by positivity)]

variable {n : ℕ}
theorem reading {q p : ℝ} (lo : 0 < q) (hi : q < 1)
    (pp : 0 < p) (cap : p < 1-q^2)
    (P : ℕ → Table n → Table n) {H G : Table n} (h : H.PosSemidef) (g : G.PosSemidef)
    (c : ℕ → ℝ) (t : ℕ)
    (d : ∀ i ≤ t, ∃ b, Delivery (P i) b)
    (f : ∀ i ≤ t, Pays (P i) (exponent q p (t-i)) (c i)) :
    exp (-(∑ i ∈ range (t+1), c i)) * (gauge H p * gauge G (exponent q p t)) ≤
      pair H (trajectory n q P G (t+1)) / Fintype.card (AllWires.box n).pos := by
  let X := trajectory n q P G
  have step (i : ℕ) (u : i ≤ t) : (X i).PosSemidef ∧
      exp (-(∑ j ∈ range i, c j)) * gauge G (exponent q p t) ≤
        gauge (X i) (exponent q p (t-i)) := by
    induction i with
    | zero => simpa only [X,trajectory,sum_range_zero,neg_zero,exp_zero,one_mul,Nat.sub_zero]
        using And.intro g (le_refl (gauge G (exponent q p t)))
    | succ i ih =>
      have l : i ≤ t := by omega
      obtain ⟨_,m⟩ := d i l
      obtain ⟨x,b⟩ := ih l
      have y := m.pos x
      have a := (mul_le_mul_of_nonneg_left b (exp_pos (-(c i))).le).trans (f i l x)
      rw [← mul_assoc, ← exp_add,add_comm,← neg_add, ← sum_range_succ] at a
      have v := (rangePower lo hi pp cap (t-(i+1))).1
      have e : 1-(1-exponent q p (t-i))/q^2 = exponent q p (t-(i+1)) := by
        rw [show t-i = t-(i+1)+1 by omega,advance lo]
      have w := ReadPower.weather n y lo hi.le (rangePower lo hi pp cap (t-i)).2.1
        (e.symm ▸ v : 0 < 1-(1-exponent q p (t-i))/q^2)
      rw [e] at w
      exact ⟨WashLimits.positive (actual n) y lo.le hi.le,a.trans w⟩
  obtain ⟨x,b⟩ := step t le_rfl
  obtain ⟨_,m⟩ := d t le_rfl
  have a := (mul_le_mul_of_nonneg_left b (exp_pos (-(c t))).le).trans (f t le_rfl x)
  rw [← mul_assoc,← exp_add,add_comm,← neg_add,← sum_range_succ,Nat.sub_self] at a
  have r := rangePower lo hi pp cap 0
  have eq : q^2 = (1-p)*(1-exponent q p 0) := by
    rw [exponent,sub_sub_cancel,pow_one,mul_div_cancel₀ _ (by nlinarith : 1-p ≠ 0)]
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left a (gaugePos h p)).trans
    (ClosedWash.pairBound n h (m.pos x) pp r.1 r.2.1 lo eq.le)

end ReadPair
#print axioms ReadPair.rangePower
#print axioms ReadPair.advance
#print axioms ReadPair.reading
