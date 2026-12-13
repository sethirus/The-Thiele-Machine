import ThieleBook.RoomBudget
import ThieleBook.SealedMemory

/-! Count entropy immediately after the last noise, without applying the final
    control. Even a perfect store must have enough unused room for its wash. -/
noncomputable section
open QuantumMemory
open scoped MatrixMap
namespace SealedMemory
variable {k n : ℕ} {p : Prob} {Φ : ℕ → CPTPMap (Fin n → Bool) (Fin n → Bool)}
  {ρ₀ : MState ((Fin k → Bool) × (Fin n → Bool))}

theorem last_layer (dial : SingleSiteDial k n p)
    (T : ℕ) (pos : 0 < T) (unital : ∀ j, j+1 < T → (Φ j).map 1 = 1)
    (ell : ℝ) (read : ∀ j < T, ell ≤ coherence (noisyRun p Φ ρ₀ j)) :
    let a := (1 - 2*(p:ℝ))^2
    (1-a) * T * ell + a * ell ≤ a * ((n+k) * Real.log 2 - Sᵥₙ ρ₀) := by
  intro a
  have fix : ∀ (i : Fin n) (x : MState ((Fin k → Bool) × (Fin n → Bool))),
      erase i (noise p i x) = erase i x := fun i x => pinch_after_phase p _ x
  have comm : ∀ (i j : Fin n) (x : MState ((Fin k → Bool) × (Fin n → Bool))),
      erase i (noise p j x) = noise p j (erase i x) := fun i j x => pinch_phase_comm p _ _ x
  have h := RoomBudget.noisy
    (fun j => Sᵥₙ (run p Φ ρ₀ j)) (fun j => Sᵥₙ (noisyRun p Φ ρ₀ j))
    (fun j => coherence (run p Φ ρ₀ j)) (fun j => coherence (noisyRun p Φ ρ₀ j))
    (fun _ => 0) T pos ((n+k) * Real.log 2) ell a (sq_nonneg _)
    (by unfold a; nlinarith [p.2.1, p.2.2])
    (fun j _ => by
      have e := TickBudget.erased_noisy fix comm (List.finRange n) (run p Φ ρ₀ j)
      simp only [coherence, TickBudget.coherence, noisyRun, e]
      ring)
    (fun j _ => TickBudget.tensorizes fix comm (fun i j x => other_site p _ _ x) (sq_nonneg _)
      dial _ _)
    read
    (fun j hj => by
      have c := local_control (Φ j) (unital j hj) (noisyRun p Φ ρ₀ j)
      rw [← run_succ] at c
      simpa using c)
    (by
      have cap := Sᵥₙ_le_log_d (TickBudget.erased erase (List.finRange n) (noisyRun p Φ ρ₀ (T-1)))
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at cap
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at cap
      simp only [coherence, TickBudget.coherence]
      linarith)
  simpa [run] using h

/-- One-pair bound, in bits, for any actual accepted score above one half.
    The one-site entropy inequality is an explicit input as in row 91b. -/
theorem one_pair_reserve {ρ : MState ((Fin 1 → Bool) × (Fin n → Bool))}
    (dial : SingleSiteDial 1 n p) (T : ℕ) (pos : 0 < T)
    (unital : ∀ j, j+1 < T → (Φ j).map 1 = 1)
    (Λ : CPTPMap (Fin n → Bool) (Fin 1 → Bool)) :
    let a := (1 - 2*(p:ℝ))^2
    let F : ℝ := (targetRead (pairs (Fin 1 → Bool))).measure
      (((CPTPMap.id (dIn := Fin 1 → Bool)).prod Λ) (run p Φ ρ T)) true
    let L := 1 - Real.binEntropy F / Real.log 2
    1/2 < F → ((1-a)*T + a)*L ≤ a * (n + 1 - Sᵥₙ ρ / Real.log 2) := by
  intro a F L hF
  have l2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have F1 : F ≤ 1 := ((targetRead (pairs (Fin 1 → Bool))).measure _ true).2.2
  have bound := last_layer (ρ₀ := ρ) dial T pos unital (Real.log 2 - Real.binEntropy F)
    (fun j hj => by
      obtain ⟨v, vk, _, vp, cost⟩ := tick_readout Λ T j hj
      exact (TickBudget.one_bit_cost hF.le F1 (vp (by linarith)) (by simpa using vk)).trans cost)
  have e : Real.log 2 - Real.binEntropy F = Real.log 2 * L := by
    unfold L; field_simp
  rw [e] at bound
  apply le_of_mul_le_mul_left _ l2
  have conv : Real.log 2 * (a * (n + 1 - Sᵥₙ ρ / Real.log 2)) =
      a * ((n + 1) * Real.log 2 - Sᵥₙ ρ) := by
    field_simp
  rw [conv]
  push_cast at bound
  unfold a
  linarith

end SealedMemory
/-- info: 'SealedMemory.last_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SealedMemory.last_layer
/-- info: 'SealedMemory.one_pair_reserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SealedMemory.one_pair_reserve
