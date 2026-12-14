import MaskRound

/- Retain the bound for every possible local decoder at every
   block boundary. The threshold may change between blocks. -/
noncomputable section
open scoped MatrixMap
open Majority PairTest Finset SealedMemory MaskCap MaskRound
namespace MaskBlock
set_option maxRecDepth 4096
variable {n : ℕ} (p : Prob) (Φ : ℕ → CPTPMap (Wire n) (Wire n))
  (ρ : MState (WidthTest.Space n)) {c s : ℝ} {j : ℕ}

theorem one (hs : 0 ≤ s) (bound : Cap (run p Φ ρ j) c) :
    Cap (run p Φ ρ (j+1)) (s/2 + (1-common p s n)*c) := by
  intro D
  have h := nextLayer _ (D ∘ₘ Φ j) p hs bound
  rw [MaskRound.get,Round.score,SealedMemory.prod_comp,CPTPMap.compose_eq,joint_noise] at h
  rw [Round.score,run_succ]
  exact h

theorem block (hs : 0 ≤ s) (pos : 0 < common p s n)
    (bound : Cap (run p Φ ρ j) c) (k : ℕ) :
    let b := s/(2*common p s n)
    Cap (run p Φ ρ (j+k)) (b+(c-b)*(1-common p s n)^k) := by
  intro b
  induction k with
  | zero => simpa using bound
  | succ k ih =>
    have eq : b * common p s n = s/2 := by unfold b; field_simp
    have e : b+(c-b)*(1-common p s n)^(k+1) =
        s/2+(1-common p s n)*(b+(c-b)*(1-common p s n)^k) := by
      rw [pow_succ]
      linear_combination eq
    rw [e]
    exact one p Φ ρ hs ih

theorem capped (x : MState (WidthTest.Space n)) : Cap x 1 :=
  fun D => ((QuantumMemory.targetRead (pairs Safe)).measure
    (((CPTPMap.id (dIn := Safe)).prod D) x) true).2.2

theorem result (bound : Cap (run p Φ ρ j) c) (D : CPTPMap (Wire n) Safe) :
    readout p Φ ρ D j ≤ c := bound D

#print axioms one
#print axioms block
#print axioms capped
#print axioms result
end MaskBlock
