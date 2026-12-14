import SignalDepth

/- Start with the two actual trace-one histories. The equation for
   the signed signal, including its factor of one half, is a result. -/
noncomputable section
open Real Matrix SignalEcho SignalChain SignalDelivery SignalSize SignalDepth
  AgeState WireNoise
namespace SignalStates
variable {n : ℕ} {D : Table n → Table n} {q c : ℝ}

theorem increase (d : Delivery D c) {b : ℝ} (h : c ≤ b) : Delivery D b := by
  refine ⟨d.sub, d.pos, d.trace, fun X => (d.size X).trans ?_⟩
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr h)
  rw [← SignalPort.normalized_eq]
  exact div_nonneg (PortPower.positive _) (by positivity)

theorem scales (d : Delivery D c) (X : Table n) :
    D (scale X) = scale (D X) ∧ D (SignalEcho.half X) = SignalEcho.half (D X) := by
  have add (A B : Table n) : D (A+B) = D A + D B := by
    rw [← sub_eq_iff_eq_add, ← d.sub, add_sub_cancel_right]
  have nat (k : ℕ) : D (k • X) = k • D X := by
    induction k with
    | zero => simpa using d.sub X X
    | succ k ih => rw [succ_nsmul,add,ih,succ_nsmul]
  have f : D (scale X) = scale (D X) := by
    simp only [scale, Nat.cast_smul_eq_nsmul, nat]
  have twice (A : Table n) : SignalEcho.half A + SignalEcho.half A = scale A := by
    rw [SignalEcho.half,← add_smul]
    norm_num
  refine ⟨f, ?_⟩
  have e : D (SignalEcho.half X) + D (SignalEcho.half X) =
      SignalEcho.half (D X) + SignalEcho.half (D X) := by rw [← add,twice,f,twice]
  simpa only [smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0), one_smul]
    using congrArg (fun Z : Table n => (1/2 : ℝ) • Z)
      (show (2:ℝ) • D (SignalEcho.half X) = (2:ℝ) • SignalEcho.half (D X) by
        simpa only [two_smul ℝ] using e)

theorem earlier {X : ℕ → Table n} {k : ℕ} (h : ∀ i, density (X i))
    (past : ∀ i, ∃ (w : ℕ) (P : Table n → Table n), w ≤ k ∧ Delivery P (w * log 2) ∧
        X i = noise n q (P (X (i+1)))) : History n q (k * log 2) X := by
  refine ⟨h, fun i => ?_⟩
  obtain ⟨w,P,u,d,f⟩ := past i
  refine ⟨P, increase d (mul_le_mul_of_nonneg_right (by exact_mod_cast u) (by positivity)), ?_⟩
  rw [f, (scales d _).1,scale,scale, ((WashProduct.laws (actual n)).2 q).scale]

theorem actualPair {X Y : ℕ → Table n} {k T : ℕ} {w : ℕ → ℕ} {ε : ℝ}
    (x : History n q (k * log 2) X) (y : History n q (k * log 2) Y)
    (P : ℕ → Table n → Table n) (d : ∀ i < T, Delivery (P i) (w i * log 2))
    (f : ε < amt (SignalEcho.half (trajectory n q P (X 0) T) -
                  SignalEcho.half (trajectory n q P (Y 0) T))) :
    separates q ε k T w := by
  let H := SignalEcho.half (X 0) - SignalEcho.half (Y 0)
  have eq (i : ℕ) (l : i ≤ T) :
      trajectory n q P H i = SignalEcho.half (trajectory n q P (X 0) i) -
        SignalEcho.half (trajectory n q P (Y 0) i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have law := (WashProduct.laws (actual n)).2 q
      rw [trajectory,ih (by omega), (d i l).sub,(scales (d i l) _).2,(scales (d i l) _).2,
        trajectory,trajectory,sub_eq_add_neg, law.sum]
      have neg (A : Table n) : noise n q (-A) = -noise n q A := by
        simpa using law.scale (-1) A
      simp only [neg,SignalEcho.half,scale,law.scale,sub_eq_add_neg]
  exact ⟨n,X,Y,P,x,y,d, (eq T le_rfl).symm ▸ f⟩

end SignalStates
#print axioms SignalStates.increase
#print axioms SignalStates.scales
#print axioms SignalStates.earlier
#print axioms SignalStates.actualPair
