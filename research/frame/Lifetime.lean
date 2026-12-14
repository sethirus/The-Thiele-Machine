import Uniform
import Charge
import Attain

/- Both inequalities refer to the original sealed protocol. The constants
   are chosen before the size, code and controls. -/
noncomputable section
open Real QuantumMemory SealedMemory PairTest Joined
namespace Lifetime

set_option maxRecDepth 4096 in
theorem order (p : Prob) {δ : ℝ}
    (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2) (dp : 0 < δ) (target : δ < 1/2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∃ t : ℕ, c * n / log n ≤ t ∧ Attain.can p n t (1/2+δ)) ∧
      ∀ (t : ℕ) (enc : CPTPMap Safe (Wire n)) (Φ : ℕ → CPTPMap (Wire n) (Wire n))
        (Λ : CPTPMap (Wire n) Safe), (∀ j, (Φ j).map 1 = 1) →
        1/2 + δ ≤ readout p Φ (start enc) Λ t → (t:ℝ) ≤ C*n/log n := by
  obtain ⟨c,cp,N,a⟩ := Attain.asymptotic p hp half target
  let K := Uniform.K p
  let C := max 2 (8*slope p δ K)
  have big : 0 < C := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (le_max_left _ _)
  obtain ⟨M,m⟩ := exists_nat_gt (max 1 (exp (-4*log (2*Joined.A δ K))))
  refine ⟨c,C,cp,big,max N M,?_⟩
  intro n h
  obtain ⟨i,j⟩ := max_le_iff.mp h
  refine ⟨a n i,?_⟩
  intro t enc Φ Λ ok endtest
  obtain ⟨np,l⟩ := max_lt_iff.mp (m.trans_le (Nat.cast_le.mpr j))
  have large : -4*log (2*Joined.A δ K) ≤ log n := by
    rw [← exp_le_exp, exp_log (show 0 < (n:ℝ) by linarith)]
    exact l.le
  rcases Nat.eq_zero_or_pos t with z|tp
  · rw [z,Nat.cast_zero]
    exact div_nonneg (mul_nonneg big.le (Nat.cast_nonneg _)) (log_pos np).le
  have k : 0 < K := (Uniform.ranges hp half).2.2.2.2
  have noise : 0 < 1-(1-2*(p:ℝ))^2 := by nlinarith
  exact Charge.upper Φ enc Λ (Uniform.one hp half _) dp k.le noise ok np large tp endtest

set_option maxRecDepth 4096 in
theorem sealed (p : Prob) {δ : ℝ}
    (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2) (dp : 0 < δ) (target : δ < 1/2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∃ t : ℕ, c * n / log n ≤ t ∧
        ∃ (enc : CPTPMap (Fin 1 → Bool) (Fin n → Bool))
          (Φ : ℕ → CPTPMap (Fin n → Bool) (Fin n → Bool))
          (Λ : CPTPMap (Fin n → Bool) (Fin 1 → Bool)),
          (∀ j, (Φ j).IsUnitary) ∧ (∀ j, (Φ j).map 1 = 1) ∧
          1/2 + δ ≤ ((targetRead (pairs (Fin 1 → Bool))).measure
            (((CPTPMap.id (dIn := Fin 1 → Bool)).prod Λ)
              (run p Φ (((CPTPMap.id (dIn := Fin 1 → Bool)).prod enc)
                (MState.pure (pairs (Fin 1 → Bool)))) t)) true : ℝ)) ∧
      ∀ (t : ℕ) (enc : CPTPMap (Fin 1 → Bool) (Fin n → Bool))
        (Φ : ℕ → CPTPMap (Fin n → Bool) (Fin n → Bool))
        (Λ : CPTPMap (Fin n → Bool) (Fin 1 → Bool)), (∀ j, (Φ j).map 1 = 1) →
        1/2 + δ ≤ ((targetRead (pairs (Fin 1 → Bool))).measure
          (((CPTPMap.id (dIn := Fin 1 → Bool)).prod Λ)
            (run p Φ (((CPTPMap.id (dIn := Fin 1 → Bool)).prod enc)
              (MState.pure (pairs (Fin 1 → Bool)))) t)) true : ℝ) →
        (t:ℝ) ≤ C*n/log n :=
  order p hp half dp target

/-- info: 'Lifetime.sealed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sealed
#print axioms order
end Lifetime
