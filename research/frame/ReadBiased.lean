import ReadCoins

/- No cost premise in the last bound. Each replacement certified by
   ReadCoins.morning supplies the whole family of powers. -/
noncomputable section
open Real ReadCoins ReadDigits ReadPair SignalChain SignalSize WireNoise
  ReadStretch PortHistory ReservoirLimit
namespace ReadBiased

def per (s : ℕ) := 64 * ReadDigits.price (exponent (1/2) (1/6) s) / log 2

theorem four : per 0 + per 1 + per 2 + per 3 ≤ 64*(180+42+11+3)/1000 := by
  obtain ⟨a,b,c,d⟩ := digits
  have h₀ := small a (by decide) (by decide)
  have h₁ := small b (by decide) (by decide)
  have h₂ := small c (by decide) (by decide)
  have h₃ := small d (by decide) (by decide)
  unfold per
  rw [← add_div,← add_div,← add_div, div_le_iff₀ (log_pos (by norm_num))]
  norm_num [exponent] at h₀ h₁ h₂ h₃ ⊢
  linarith only [h₀,h₁,h₂,h₃]

theorem bound {n T : ℕ} {P : ℕ → Table n → Table n}
    (d : ∀ i < T, supplied 64 (P i))
    {X : Table n} (x : ready X (budget (theta (1/2)) (64 * log 2)))
    (live : 1/4 ≤ amt (trajectory n (1/2) P X T)) : T < 2^26 := by
  refine ReadExample.discounted (fun i l => (d i l).1) x live per ?_ four
  intro i l s A ha
  have u := rangePower (q := 1/2) (p := 1/6) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) s
  rw [per, div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne']
  simpa only [Nat.cast_ofNat] using (d i l).2 _ u.1 u.2.1 ha

end ReadBiased
#print axioms ReadBiased.four
#print axioms ReadBiased.bound
