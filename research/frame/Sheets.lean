import Flow
import Linked
import Wipe

noncomputable section
open Flow Vote Blocks QuantumMemory SealedMemory
set_option maxRecDepth 4096
/- The initial uncertainty in the multi-pair estimate also counts.
   Use the end-of-run wash for positive scores and times. -/
namespace Reserve
variable {k n : ℕ} {p : Prob} {Φ : ℕ → CPTPMap (Fin n → Bool) (Fin n → Bool)}
  {ρ : MState ((Fin k → Bool) × (Fin n → Bool))}

theorem room (x : MState ((Fin k → Bool) × (Fin n → Bool))) :
    0 ≤ n + k - Sᵥₙ x / Real.log 2 := by
  have h := Sᵥₙ_le_log_d x
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
  rw [sub_nonneg, div_le_iff₀ (Real.log_pos (by norm_num))]
  linarith

theorem several (T : ℕ) (u : ∀ j, j+1 < T → (Φ j).map 1 = 1)
    (Λ : CPTPMap (Fin n → Bool) (Fin k → Bool)) :
    let a := (1 - 2*(p:ℝ))^2
    let F : ℝ := (targetRead (pairs (Fin k → Bool))).measure
      (((CPTPMap.id (dIn := Fin k → Bool)).prod Λ) (run p Φ ρ T)) true
    (1-a)*T*(k*F - Real.binEntropy F / Real.log 2) ≤
      a * (n+k-Sᵥₙ ρ / Real.log 2) := by
  intro a F
  have a0 : 0 ≤ a := sq_nonneg _
  have l2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have F0 : 0 ≤ F := ((targetRead (pairs (Fin k → Bool))).measure _ true).2.1
  have F1 : F ≤ 1 := ((targetRead (pairs (Fin k → Bool))).measure _ true).2.2
  have cap := mul_nonneg a0 (room ρ)
  by_cases pos : 0 < T
  · by_cases cheap : k*F - Real.binEntropy F / Real.log 2 ≤ 0
    · have a1 : 0 ≤ 1-a := by unfold a; nlinarith [p.2.1,p.2.2]
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) cheap).trans cap
    have Fp : 0 < F := lt_of_le_of_ne F0 (by
      intro e
      exact cheap (by rw [← e]; simp))
    have h := last_layer (ρ₀:=ρ) (Site.all k n p) T pos u
      (k*F*Real.log 2 - Real.binEntropy F) (fun j hj => by
        obtain ⟨v,vk,v1,vp,cost⟩ := tick_readout Λ T j hj
        exact (TickBudget.k_bit_cost k F0 F1 (vp Fp) v1 vk).trans cost)
    let L := k*F - Real.binEntropy F / Real.log 2
    have e : k*F*Real.log 2 - Real.binEntropy F = Real.log 2 * L := by
      unfold L; field_simp
    rw [e] at h
    have spare := mul_nonneg a0 (mul_nonneg l2.le (le_of_not_ge cheap))
    apply le_of_mul_le_mul_left _ l2
    have conv : Real.log 2 * (a * (n+k-Sᵥₙ ρ / Real.log 2)) =
        a * ((n+k)*Real.log 2 - Sᵥₙ ρ) := by field_simp
    rw [conv]
    unfold L at h
    dsimp only [a] at spare ⊢
    linarith
  · rw [show T=0 by omega,Nat.cast_zero,mul_zero,zero_mul]
    exact cap

end Reserve

namespace Sheets

variable {k n m b t : ℕ} {p : Prob}
def score (x : Flow.Joint k k) : ℝ :=
  (targetRead (pairs (Wire k))).measure x true

theorem many {x : Flow.Joint k n} {y : Flow.Joint k m} (w : Runs p x y t b)
    (Λ : CPTPMap (Wire m) (Wire k)) :
    let a := (1-2*(p:ℝ))^2
    let F := score (act Λ y)
    (1-a)*t*(k*F - Real.binEntropy F / Real.log 2) ≤ a * (n + (b:ℝ) + k - Sᵥₙ x / Real.log 2) := by
  obtain ⟨ρ,Φ,D,u,en,eq⟩ := simulate p w Λ
  have h := Reserve.several (p:=p) (ρ:=ρ) t (fun j _ => u j) D
  dsimp only at h
  dsimp only
  rw [← eq]
  unfold score act Wire
  rw [Nat.cast_add] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (div_le_div_of_nonneg_right en (Real.log_pos (by norm_num)).le) _) (sq_nonneg _))

theorem one {x : Flow.Joint 1 n} {y : Flow.Joint 1 m} (w : Runs p x y t b) (pos : 0 < t)
    (Λ : CPTPMap (Wire m) (Wire 1)) :
    let a := (1-2*(p:ℝ))^2
    let F := score (act Λ y)
    1/2 < F → ((1-a)*t+a)*(1-Real.binEntropy F / Real.log 2) ≤
      a*(n+(b:ℝ)+1-Sᵥₙ x / Real.log 2) := by
  obtain ⟨ρ,Φ,D,u,en,eq⟩ := simulate p w Λ
  have h := Linked.one_pair_reserve (p:=p) (ρ:=ρ) t pos (fun j _ => u j) D
  dsimp only
  rw [← eq]
  unfold score act Wire
  dsimp only at h
  rw [Nat.cast_add] at h
  intro high
  exact (h high).trans (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (div_le_div_of_nonneg_right en (Real.log_pos (by norm_num)).le) _) (sq_nonneg _))

theorem fair {x : Flow.Joint 1 n} {y : Flow.Joint 1 m} (w : Runs p x y t b) (pos : 0 < t)
    (Λ : CPTPMap (Wire m) (Wire 1)) (half : (p:ℝ) = 1/2) : score (act Λ y) ≤ 1/2 := by
  by_contra! bad
  have h := one w pos Λ bad
  have s : 0 < 1 - Real.binEntropy (score (act Λ y)) / Real.log 2 := by
    rw [sub_pos,div_lt_one (Real.log_pos (by norm_num))]
    exact Real.binEntropy_lt_log_two.2 (by intro e;rw [e] at bad;norm_num at bad)
  rw [half] at h
  norm_num at h
  exact (not_lt.mpr h) (by positivity)

theorem bill {x : Flow.Joint 1 n} {y : Flow.Joint 1 m} (w : Runs p x y t b)
    (Λ : CPTPMap (Wire m) (Wire 1)) :
    let a := (1-2*(p:ℝ))^2
    let F := score (act Λ y)
    1/2 < F → 0 < a →
      (1-a)*t*(1-Real.binEntropy F / Real.log 2)/a - (n+1-Sᵥₙ x / Real.log 2) ≤ b := by
  intro a F high pos
  by_cases run : 0 < t
  · have bound := one w run Λ high
    have l : 0 < 1 - Real.binEntropy F / Real.log 2 := by
      rw [sub_pos,div_lt_one (Real.log_pos (by norm_num))]
      exact Real.binEntropy_lt_log_two.2 (by intro e;rw [e] at high;norm_num at high)
    rw [sub_le_iff_le_add,div_le_iff₀ pos]
    change ((1-a)*t+a)*(1-Real.binEntropy F / Real.log 2) ≤
      a*(n+(b:ℝ)+1-Sᵥₙ x / Real.log 2) at bound
    linarith [mul_pos pos l]
  · have c := Reserve.room x
    rw [Nat.cast_one] at c
    rw [show t=0 by omega,Nat.cast_zero,mul_zero,zero_mul,zero_div,zero_sub]
    exact (neg_nonpos.mpr c).trans (by positivity)

#print axioms bill
#print axioms many
#print axioms one
#print axioms fair
end Sheets
