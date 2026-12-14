import Site
import ThieleBook.LastLayer

/- Supply the single-site proof to the original sealed protocols.
   The supplies conclusion is for an enlarged box, with the
   correspondence to resets still a separate obligation. -/
noncomputable section
open scoped MatrixMap
open QuantumMemory SealedMemory
namespace Linked
variable {k n : ℕ} {p : Prob} {Φ : ℕ → CPTPMap (Fin n → Bool) (Fin n → Bool)}
  {ρ₀ : MState ((Fin k → Bool) × (Fin n → Bool))}

theorem sealed_memory (unital : ∀ j, (Φ j).map 1 = 1)
    (Λ : CPTPMap (Fin n → Bool) (Fin k → Bool)) (T : ℕ) :
    let a := (1 - 2*(p:ℝ))^2
    let b := 1 - a
    let F : ℝ := (targetRead (pairs (Fin k → Bool))).measure
      (((CPTPMap.id (dIn := Fin k → Bool)).prod Λ) (run p Φ ρ₀ T)) true
    let h := Real.binEntropy F / Real.log 2
    (∀ x : MState ((Fin k → Bool) × (Fin n → Bool)),
      b * coherence x ≤
        Sᵥₙ (((CPTPMap.id (dIn := Fin k → Bool)).prod (boxNoise p (List.finRange n))) x) - Sᵥₙ x) ∧
    b * T * (k * F - h) ≤ a * (n + k) ∧
    (k = 1 → 1/2 < F →
      b * T * (1 - h) ≤ a * (n + 1) ∧
      (0 < (p:ℝ) → (p:ℝ) < 1 → (T:ℝ) ≤ a * (n + 1) / (b * (1 - h)))) :=
  SealedMemory.sealed_memory (ρ₀ := ρ₀) (Site.all k n p) unital Λ T

theorem supplies {m : ℕ} {Φ : ℕ → CPTPMap (Fin (n + m) → Bool) (Fin (n + m) → Bool)}
    {ρ₀ : MState ((Fin 1 → Bool) × (Fin (n + m) → Bool))}
    (unital : ∀ j, (Φ j).map 1 = 1)
    (Λ : CPTPMap (Fin (n + m) → Bool) (Fin 1 → Bool)) (T : ℕ) :
    let a := (1 - 2*(p:ℝ))^2
    let b := 1 - a
    let F : ℝ := (targetRead (pairs (Fin 1 → Bool))).measure
      (((CPTPMap.id (dIn := Fin 1 → Bool)).prod Λ) (run p Φ ρ₀ T)) true
    let h := Real.binEntropy F / Real.log 2
    1/2 < F → 0 < a → b * T * (1 - h) / a - (n + 1) ≤ m :=
  SealedMemory.supplies (n := n) (m := m) (ρ₀ := ρ₀) (Site.all 1 (n + m) p) unital Λ T

theorem one_pair_reserve {ρ : MState ((Fin 1 → Bool) × (Fin n → Bool))}
    (T : ℕ) (pos : 0 < T)
    (unital : ∀ j, j+1 < T → (Φ j).map 1 = 1)
    (Λ : CPTPMap (Fin n → Bool) (Fin 1 → Bool)) :
    let a := (1 - 2*(p:ℝ))^2
    let F : ℝ := (targetRead (pairs (Fin 1 → Bool))).measure
      (((CPTPMap.id (dIn := Fin 1 → Bool)).prod Λ) (run p Φ ρ T)) true
    let L := 1 - Real.binEntropy F / Real.log 2
    1/2 < F → ((1-a)*T + a)*L ≤ a * (n + 1 - Sᵥₙ ρ / Real.log 2) :=
  SealedMemory.one_pair_reserve (ρ := ρ) (Site.all 1 n p) T pos unital Λ

#print axioms sealed_memory
#print axioms supplies
#print axioms one_pair_reserve
end Linked
