import MaskBlock
import MaskCount

/- To certify long blocks retain just four terms of a positive
   expansion. All remaining comparisons are rational. -/
noncomputable section
open Finset PairTest MaskRound MaskCap MaskCount SealedMemory
namespace MaskSteps

def few (D : ℕ) (d : ℝ) := ∑ i ∈ range 4, d^i * (D.choose i:ℝ)

theorem power {D : ℕ} {d l : ℝ} (days : 3 ≤ D) (lo : 0 ≤ d)
    (high : d ≤ l) (endpt : l ≤ 1) :
    (1-l)^D * few D d ≤ 1 := by
  have a : few D d ≤ (d+1)^D := by
    rw [add_pow]
    simp only [one_pow,mul_one]
    apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega : 4 ≤ D+1))
    intros
    positivity
  have b : 0 ≤ 1-l := sub_nonneg.mpr endpt
  refine (mul_le_mul_of_nonneg_left a (pow_nonneg b D)).trans ?_
  rw [← mul_pow]
  apply pow_le_one₀ (by positivity)
  nlinarith

theorem bound {D : ℕ} {d l h b c : ℝ} (days : 3 ≤ D) (lo : 0 ≤ d)
    (high : d ≤ l) (endpt : l ≤ 1) (bh : b ≤ h) (hc : h ≤ c)
    (pos : 0 < few D d) :
    b+(c-b)*(1-l)^D ≤ h+(c-h)/few D d := by
  have u := power days lo high endpt
  have t : (1-l)^D ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  calc
    _ ≤ h+(c-h)*(1-l)^D := by nlinarith
    _ ≤ _ := by
      gcongr
      rw [le_div_iff₀ pos,mul_assoc]
      exact mul_le_of_le_one_right (by linarith) u

variable {n j D : ℕ} (Φ : ℕ → CPTPMap (Wire n) (Wire n))
  (ρ : MState (WidthTest.Space n)) {c h s d r : ℝ}

theorem certificate (days : 3 ≤ D) (hs : 0 ≤ s) (lo : 0 < d)
    (high : d ≤ common quarter s n) (endpt : common quarter s n ≤ 1)
    (bh : s/(2*common quarter s n) ≤ h) (hc : h ≤ c)
    (pos : 0 < few D d) (target : h+(c-h)/few D d ≤ r)
    (cap : Cap (run quarter Φ ρ j) c) :
    Cap (run quarter Φ ρ (j+D)) r := by
  have e := MaskBlock.block quarter Φ ρ hs (lo.trans_le high) cap D
  intro decoder
  exact (e decoder).trans ((bound days lo.le high endpt bh hc pos).trans target)

#print axioms power
#print axioms bound
#print axioms certificate
end MaskSteps
