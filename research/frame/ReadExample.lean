import ReadStates

/- The two resource bounds use the same 64-wire cap on the far past.
   The discount for the biased coins applies only in the common suffix. -/
noncomputable section
open Real Finset WireNoise SignalChain SignalSize SignalDelivery PortHistory
  ReservoirLimit ReadAllowance ReadPair ReadBlock ReadStretch ReadWindow ReadDepth
namespace ReadExample
variable {n T : ℕ} {P : ℕ → Table n → Table n} {X : Table n}

theorem four (d : ∀ i < T, admitted 64 (P i))
    (x : ready X (budget (theta (1/2)) (64 * log 2)))
    (live : 1/4 ≤ amt (trajectory n (1/2) P X T))
    (C : ℕ → ℝ)
    (f : ∀ i < T, ∀ s, Pays (P i) (exponent (1/2) (1/6) s) (C s * log 2))
    (h : ℕ) (room : 2^h*4 ≤ T) :
    (h:ℝ) ≤ 8 + (C 0 + C 1 + C 2 + C 3) + (146/3)*(3/637) := by
  have g := ReadWindow.total (q := 1/2) (p := 1/6) (ε := 1/4) (t := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i l => (d i l).1) x live (c := fun _ s => C s * log 2) f
    (J := 2^h) (by positivity) room
  have m : ∀ j, bill (1/2) (1/4) (1/6) (64 * log 2) 3 (fun _ s => C s * log 2) j =
      (C 0 + C 1 + C 2 + C 3 + (146/3)*(3/637))*log 2 := by
    intro j
    have e : log ((1:ℝ)/4/2) = -3 * log 2 := by
      rw [show (1:ℝ)/4/2 = (2^3)⁻¹ by norm_num,log_inv,log_pow]
      push_cast
      ring
    simp only [bill, sum_range_succ, sum_range_zero, extra,e,budget,theta,last,exponent]
    norm_num
    ring
  simp only [Nat.cast_ofNat,m,sum_const,card_range,nsmul_eq_mul] at g
  have b := le_of_mul_le_mul_left g (by positivity)
  have e : log ((1:ℝ)/4) = -2 * log 2 := by
    rw [show (1:ℝ)/4 = (2^2)⁻¹ by norm_num,log_inv,log_pow]
    push_cast
    ring
  rw [ReadBlock.charge, Nat.cast_pow, Nat.cast_ofNat, log_mul (by positivity) (by positivity),
    log_pow,log_mul (by norm_num) (by positivity),log_rpow (by norm_num),e] at b
  apply le_of_mul_le_mul_right _ (log_pos (by norm_num : (1:ℝ) < 2))
  linarith

theorem wires (d : ∀ i < T, admitted 64 (P i))
    (x : ready X (budget (theta (1/2)) (64 * log 2)))
    (live : 1/4 ≤ amt (trajectory n (1/2) P X T)) : T < 2^45 := by
  by_contra! h
  have g := four d x live (fun s => last (1/2) (1/6) s * 64) (by
    intro i l s A ha
    have u := rangePower (q := 1/2) (p := 1/6) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) s
    rw [mul_assoc]
    exact (d i l).2 _ u.1 u.2.1 ha) 43 (by norm_num at h ⊢; exact h)
  norm_num [last,exponent] at g

theorem discounted (d : ∀ i < T, admitted 64 (P i))
    (x : ready X (budget (theta (1/2)) (64 * log 2)))
    (live : 1/4 ≤ amt (trajectory n (1/2) P X T))
    (C : ℕ → ℝ)
    (f : ∀ i < T, ∀ s, Pays (P i) (exponent (1/2) (1/6) s) (C s * log 2))
    (small : C 0 + C 1 + C 2 + C 3 ≤ 64*(180+42+11+3)/1000) : T < 2^26 := by
  by_contra! h
  have g := four d x live C f 24 (by norm_num at h ⊢; exact h)
  norm_num at g
  linarith

end ReadExample
#print axioms ReadExample.four
#print axioms ReadExample.wires
#print axioms ReadExample.discounted
