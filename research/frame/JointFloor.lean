import Linked

/- A joint test, with the same charge at every layer. Keep the last
   reserve even for several pairs. Logarithms are natural until the
   final conversion to bits. -/
noncomputable section
open QuantumMemory SealedMemory Real
open scoped MatrixMap
namespace JointFloor

def loss (F r : ℝ) :=
  F * (log F - log r) + (1-F) * (log (1-F) - log (1-r))

theorem least {v r F : ℝ} (vp : 0 < v) (vr : v ≤ r) (rf : r ≤ F)
    (ft : F ≤ 1) (rt : r < 1) : loss F r ≤ loss F v := by
  have rp := vp.trans_le vr
  have sp : 0 < 1-r := by linarith
  have wp : 0 < 1-v := by linarith
  have a := log_le_sub_one_of_pos (div_pos vp rp)
  have b := log_le_sub_one_of_pos (div_pos wp sp)
  rw [log_div vp.ne' rp.ne'] at a
  rw [log_div wp.ne' sp.ne'] at b
  have hi := mul_le_mul_of_nonneg_left a (vp.trans_le (vr.trans rf)).le
  have lo := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr ft)
  have total : F * (v / r - 1) + (1-F) * ((1-v)/(1-r) - 1) ≤ 0 := by
    have sign := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr vr) (sub_nonneg.mpr rf)
    field_simp
    linarith
  unfold loss
  linarith

theorem positive {r F : ℝ} (rp : 0 < r) (rf : r < F) (ft : F ≤ 1) :
    0 < loss F r := by
  have fp := rp.trans rf
  have a := log_lt_sub_one_of_pos (div_pos rp fp) (ne_of_lt ((div_lt_one fp).mpr rf))
  rw [log_div rp.ne' fp.ne'] at a
  have hi := mul_lt_mul_of_pos_left a fp
  rw [mul_sub _ _ (1:ℝ), mul_div_cancel₀ _ fp.ne'] at hi
  unfold loss
  rcases ft.eq_or_lt with h|h
  · rw [h] at hi ⊢
    simp only [sub_self, zero_mul, add_zero]
    linarith
  have sf := sub_pos.mpr h
  have sr := sub_pos.mpr (rf.trans h)
  have b := log_le_sub_one_of_pos (div_pos sr sf)
  rw [log_div sr.ne' sf.ne'] at b
  have lo := mul_le_mul_of_nonneg_left b sf.le
  rw [mul_sub _ _ (1:ℝ), mul_div_cancel₀ _ sf.ne'] at lo
  linarith

variable {k n : ℕ} {p : Prob} {Φ : ℕ → CPTPMap (Fin n → Bool) (Fin n → Bool)}
    {ρ : MState ((Fin k → Bool) × (Fin n → Bool))}

theorem reserve (T : ℕ) (pos : 0 < T)
    (unital : ∀ j, j+1 < T → (Φ j).map 1 = 1)
    (Λ : CPTPMap (Fin n → Bool) (Fin k → Bool)) :
    let a := (1 - 2*(p:ℝ))^2
    let F : ℝ := (targetRead (pairs (Fin k → Bool))).measure
      (((CPTPMap.id (dIn := Fin k → Bool)).prod Λ) (run p Φ ρ T)) true
    let r := ((2:ℝ)^k)⁻¹
    let L := loss F r / log 2
    r < F → 0 < L ∧ ((1-a)*T+a)*L ≤ a * (n+k-Sᵥₙ ρ / log 2) := by
  intro a F r L rf
  have rp : 0 < r := by unfold r; positivity
  have ft : F ≤ 1 := ((targetRead (pairs (Fin k → Bool))).measure _ true).2.2
  have l2 := log_pos (show (1:ℝ) < 2 by norm_num)
  refine ⟨div_pos (positive rp rf ft) l2, ?_⟩
  have bound := last_layer (ρ₀ := ρ) (Site.all k n p) T pos unital (loss F r)
    (fun j hj => by
      obtain ⟨v,vk,_,vp,cost⟩ := tick_readout Λ T j hj
      exact (least (vp (rp.trans rf)) vk rf.le ft (rf.trans_le ft)).trans cost)
  unfold L
  rw [← mul_div_assoc, div_le_iff₀ l2]
  have conv : a * (n+k-Sᵥₙ ρ / log 2) * log 2 = a * ((n+k)*log 2-Sᵥₙ ρ) := by
    field_simp
  rw [conv, add_mul]
  exact bound

theorem paper (T : ℕ)
    (unital : ∀ j, j+1 < T → (Φ j).map 1 = 1)
    (Λ : CPTPMap (Fin n → Bool) (Fin k → Bool)) :
    let a := (1 - 2*(p:ℝ))^2
    let F : ℝ := (targetRead (pairs (Fin k → Bool))).measure
      (((CPTPMap.id (dIn := Fin k → Bool)).prod Λ) (run p Φ ρ T)) true
    let r := ((2:ℝ)^k)⁻¹
    let L := loss F r / log 2
    r < F → (1-a)*T*L ≤ a * (n+k) := by
  intro a F r L rf
  have ha : 0 ≤ a := sq_nonneg _
  rcases Nat.eq_zero_or_pos T with h|pos
  · rw [h, Nat.cast_zero, mul_zero, zero_mul]
    exact mul_nonneg ha (by positivity)
  obtain ⟨lp,bound⟩ := reserve (ρ := ρ) (p := p) T pos unital Λ rf
  change ((1-a)*T+a)*L ≤ a * (n+k-Sᵥₙ ρ / log 2) at bound
  rw [add_mul] at bound
  have initial := div_nonneg (Sᵥₙ_nonneg ρ) (log_pos (show (1:ℝ) < 2 by norm_num)).le
  exact (le_add_of_nonneg_right (mul_nonneg ha lp.le)).trans
    (bound.trans (mul_le_mul_of_nonneg_left (sub_le_self _ initial) ha))

end JointFloor
#print axioms JointFloor.least
#print axioms JointFloor.positive
#print axioms JointFloor.reserve
#print axioms JointFloor.paper
