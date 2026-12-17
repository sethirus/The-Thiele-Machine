import Charge
import Uniform

/- The ceiling of Lifetime.order with the final Bell test replaced by the
   quantity that test was used to supply: the trace of the negative part of
   the joint state after transposing the reference. A returned pair that
   passes the Bell test with chance 1/2+δ has at least δ of it, by
   PairTest.score. The converse fails, so this hypothesis is weaker and the
   conclusion covers more memories. The proofs follow Joined.payment,
   Joined.ceiling, Joined.upper and Lifetime.order line by line. -/
noncomputable section
open scoped Matrix ComplexOrder
open QuantumMemory SealedMemory PairTest Spill Real Joined
namespace Kept
variable {n : ℕ} {p : Prob} {δ K : ℝ}
  (Φ : ℕ → CPTPMap (Wire n) (Wire n)) (enc : CPTPMap Safe (Wire n))

/-- No later tick has more of it than an earlier one. -/
theorem falls (ρ : MState (Safe × Wire n)) {j t : ℕ} (before : j ≤ t) :
    mass p Φ ρ t ≤ mass p Φ ρ j := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le before
  unfold mass
  rw [run_add]
  exact local_loss (later p Φ j m) (run p Φ ρ j)

theorem both (ρ : MState (Safe × Wire n)) {j : ℕ}
    (keep : δ ≤ mass p Φ ρ j)
    (U V : H (Safe × Wire n))
    (u : U ≤ (pt (run p Φ ρ j))⁺) (v : V ≤ (pt (run p Φ ρ j))⁻)
    (lost : ((pt (run p Φ ρ j))⁺ - U).trace + ((pt (run p Φ ρ j))⁻ - V).trace ≤ δ/2) :
    let P := test (pt (noisyRun p Φ ρ j))
    δ/2 ≤ wrong (layer n fair) P U V ∧
    wrong (layer n p) P U V ≤ mass p Φ ρ j - mass p Φ ρ (j+1) := by
  have e := retained (layer n p) (layer n fair) (pt (run p Φ ρ j)) U V
    keep (wash _) u v lost
  have eq : (layer n p).act (pt (run p Φ ρ j)) = pt (noisyRun p Φ ρ j) := by
    rw [layer, channel, joint_noise]
    rfl
  dsimp only at e ⊢
  rw [eq] at e
  refine ⟨e.1, e.2.trans (sub_le_sub_left ?_ _)⟩
  rw [mass, run_succ]
  exact local_loss _ _

set_option maxRecDepth 4096 in
theorem toll (step : Events.One (Label × Wire n) p K)
    (cut : charged n δ) (dp : 0 < δ) (kp : 0 ≤ K) {j : ℕ}
    (keep : δ ≤ mass p Φ (start enc) j) :
    A δ K * exp (-B δ K * coherence (run p Φ (start enc) j)) ≤
      mass p Φ (start enc) j - mass p Φ (start enc) (j+1) := by
  let x := run p Φ (start enc) j
  have upper : (pt x)⁻.trace ≤ 1/2 := at_most Φ enc j
  have lower : δ ≤ (pt x)⁻.trace := keep
  obtain ⟨U,V,u0,v0,u,v,lost,price⟩ := cut x lower upper
  let w := U.trace + V.trace
  have maxw : w ≤ 2 := by
    have z := (HermitianMat.inner_ge_zero (sub_nonneg.mpr u)
      (show 0 ≤ (1 : H (Safe × Wire n)) by exact zero_le_one))
    have z' := (HermitianMat.inner_ge_zero (sub_nonneg.mpr v)
      (show 0 ≤ (1 : H (Safe × Wire n)) by exact zero_le_one))
    rw [HermitianMat.inner_one, HermitianMat.trace_sub] at z z'
    have e := congrArg (fun y : H (Safe × Wire n) => y.trace)
      (HermitianMat.posPart_add_negPart (pt x))
    dsimp only at e
    rw [HermitianMat.trace_sub, pt_one] at e
    unfold w
    linarith
  let P := test (pt (noisyRun p Φ (start enc) j))
  have hp : 0 ≤ P ∧ 0 ≤ 1-P := effects _
  obtain ⟨hr,hv⟩ := both Φ (start enc) keep U V u v lost
  have rw' : wrong (layer n fair) P U V ≤ w :=
    (bounded (layer n fair) hp.1 hp.2 u0 v0).2
  have vw : wrong (layer n p) P U V ≤ w :=
    (bounded (layer n p) hp.1 hp.2 u0 v0).2
  have rp : 0 < wrong (layer n fair) P U V := lt_of_lt_of_le (by positivity) hr
  have wp := rp.trans_le rw'
  obtain ⟨J,lab⟩ := Labels.state u0 v0 wp
  have cost := price J lab
  let M := Labels.observe hp.1 hp.2
  have read (q : Prob) : wrong (layer n q) P U V =
      w * (M.measure (((CPTPMap.id (dIn := Label)).prod (boxNoise q (List.finRange n))) J)
        true : ℝ) := Labels.same hp.1 hp.2 lab (boxNoise q (List.finRange n))
  have ef := read fair
  rw [joint_noise, fair_erase] at ef
  rw [ef] at rp
  obtain ⟨vp,b⟩ := Events.scaled M _ _ wp (Events.phases step J) rp
  rw [← read p] at vp
  rw [← ef, ← read p] at b
  refine le_trans ?_ hv
  apply TwoBudgets.spill (a := 4/δ) (k := K) (C := coherence x) dp hr rw' maxw vp vw
  refine b.trans ?_
  calc
    _ = K * (w * (Sᵥₙ (TickBudget.erased erase (List.finRange n) J) - Sᵥₙ J)) := by ring
    _ ≤ K * (4 * (4/δ) * (coherence x + log 2)) := mul_le_mul_of_nonneg_left cost kp
    _ = 4 * (4/δ) * K * (coherence x + log 2) := by ring

set_option maxRecDepth 4096 in
theorem bound (step : Events.One (Label × Wire n) p K)
    (cut : charged n δ) (dp : 0 < δ) (kp : 0 ≤ K)
    (noisePos : 0 < 1-(1-2*(p:ℝ))^2)
    (dial : SingleSiteDial 1 n p) (unital : ∀ j, (Φ j).map 1 = 1)
    {t : ℕ} (tp : 0 < t)
    (keep : δ ≤ mass p Φ (start enc) t) :
    (t:ℝ)*log (2*A δ K*t) ≤ slope p δ K * (n+1) := by
  let X := run p Φ (start enc)
  let l := 1-(1-2*(p:ℝ))^2
  have lp : 0 < l := noisePos
  have rate : 0 ≤ B δ K/l := by unfold B; positivity
  have gain (j : ℕ) : l * coherence (X j) ≤ Sᵥₙ (X (j+1)) - Sᵥₙ (X j) := by
    have h := tick_gain dial (X j)
    rw [joint_noise] at h
    have c := local_control (Φ j) (unital j) (noisyRun p Φ (start enc) j)
    rw [← run_succ (ρ₀ := start enc) (p := p) (Φ := Φ) j] at c
    exact h.trans (sub_le_sub c le_rfl)
  have full := budget (p := p) Φ enc t
  have h := TwoBudgets.logarithmic t tp (mass p Φ (start enc))
    (fun j => -Sᵥₙ (X j)) (A δ K) (B δ K/l) (by unfold A; positivity) full
    (fun j hj => by
      refine le_trans ?_ (toll Φ enc step cut dp kp (keep.trans (falls Φ (start enc) hj.le)))
      apply mul_le_mul_of_nonneg_left _ (by unfold A; positivity)
      apply exp_le_exp.mpr
      have r := mul_le_mul_of_nonneg_left (gain j) rate
      rw [← mul_assoc, div_mul_cancel₀ _ lp.ne'] at r
      change - (B δ K / l) * (-Sᵥₙ (X j) - -Sᵥₙ (X (j+1))) ≤ - B δ K * coherence (X j)
      linarith)
  have cap : Sᵥₙ (X t) ≤ ((n:ℝ) + 1) * log 2 := by
    have q := Sᵥₙ_le_log_d (X t)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at q
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at q
    push_cast at q
    linarith
  have e : -Sᵥₙ (X 0) - -Sᵥₙ (X t) ≤ ((n:ℝ) + 1)*log 2 := by
    linarith [Sᵥₙ_nonneg (X 0)]
  exact h.trans ((mul_le_mul_of_nonneg_left e rate).trans_eq (by unfold Joined.slope l; ring))

theorem ceiling (step : Events.One (Label × Wire n) p K)
    (cut : charged n δ) (dp : 0 < δ) (kp : 0 ≤ K)
    (noisePos : 0 < 1-(1-2*(p:ℝ))^2)
    (dial : SingleSiteDial 1 n p) (unital : ∀ j, (Φ j).map 1 = 1)
    (hn : 1 < (n:ℝ)) (large : -4*log (2*A δ K) ≤ log n)
    {t : ℕ} (tp : 0 < t)
    (keep : δ ≤ mass p Φ (start enc) t) :
    (t:ℝ) ≤ max 2 (8*slope p δ K) * n / log n := by
  have b : 0 ≤ slope p δ K := by
    unfold Joined.slope B
    have := log_pos (show (1:ℝ) < 2 by norm_num)
    positivity
  exact TwoBudgets.upper (Nat.cast_nonneg _) hn (by unfold A; positivity) b large
    (bound Φ enc step cut dp kp noisePos dial unital tp keep)

/-- The constant and the threshold are those of Lifetime.order. They are
    chosen before the size, encoder and controls. -/
theorem order (p : Prob) {δ : ℝ}
    (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2) (dp : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (t : ℕ) (enc : CPTPMap Safe (Wire n)) (Φ : ℕ → CPTPMap (Wire n) (Wire n)),
        (∀ j, (Φ j).map 1 = 1) →
        δ ≤ mass p Φ (start enc) t → (t:ℝ) ≤ C*n/log n := by
  let K := Uniform.K p
  let C := max 2 (8*slope p δ K)
  have big : 0 < C := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (le_max_left _ _)
  obtain ⟨M,m⟩ := exists_nat_gt (max 1 (exp (-4*log (2*Joined.A δ K))))
  refine ⟨C,big,M,?_⟩
  intro n j t enc Φ ok keep
  obtain ⟨np,l⟩ := max_lt_iff.mp (m.trans_le (Nat.cast_le.mpr j))
  have large : -4*log (2*Joined.A δ K) ≤ log n := by
    rw [← exp_le_exp, exp_log (show 0 < (n:ℝ) by linarith)]
    exact l.le
  rcases Nat.eq_zero_or_pos t with z|tp
  · rw [z,Nat.cast_zero]
    exact div_nonneg (mul_nonneg big.le (Nat.cast_nonneg _)) (log_pos np).le
  have k : 0 < K := (Uniform.ranges hp half).2.2.2.2
  have noise : 0 < 1-(1-2*(p:ℝ))^2 := by nlinarith
  exact ceiling Φ enc (Uniform.one hp half _) (Charge.paid dp) dp k.le noise
    (Site.all 1 n p) ok np large tp keep

set_option maxRecDepth 4096 in
/-- In the notation of the sealed protocol. Whatever channel returns a qubit
    from the box, if the returned pair still has δ of negative transposed
    trace then the run was no longer than C n/ln n. -/
theorem sealed (p : Prob) {δ : ℝ}
    (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2) (dp : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (t : ℕ) (enc : CPTPMap (Fin 1 → Bool) (Fin n → Bool))
        (Φ : ℕ → CPTPMap (Fin n → Bool) (Fin n → Bool))
        (Λ : CPTPMap (Fin n → Bool) (Fin 1 → Bool)), (∀ j, (Φ j).map 1 = 1) →
        δ ≤ (pt (((CPTPMap.id (dIn := Fin 1 → Bool)).prod Λ)
          (run p Φ (((CPTPMap.id (dIn := Fin 1 → Bool)).prod enc)
            (MState.pure (pairs (Fin 1 → Bool)))) t)))⁻.trace →
        (t:ℝ) ≤ C*n/log n := by
  obtain ⟨C,c,N,h⟩ := order p hp half dp
  refine ⟨C,c,N,?_⟩
  intro n big t enc Φ Λ ok keep
  exact h n big t enc Φ ok (keep.trans (local_loss Λ _))

/-- info: 'Kept.sealed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sealed

/-- info: 'Kept.order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms order
end Kept
