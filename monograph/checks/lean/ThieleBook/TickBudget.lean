import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# The counting behind the sealed-memory bound

Lean restatements of the Coq-checked counting used by row 91b:

* `TickBudget.tensorizes` and `TickBudget.layer_gain` (Coq `TensorLayer.tensorizes`,
  `TensorLayer.layer_gain`): single-site contraction, data processing at the
  other sites and the two commutation laws give the gain of a whole noise layer;
* `TickBudget.ticks_bound` (Coq `RealBudget.ticks_bound`): the tick count;
* `TickBudget.one_bit_cost` and `TickBudget.k_bit_cost` (Coq `one_bit_readout`,
  `k_bit_readout`): the binary readout costs in nats.
-/

noncomputable section
open Real

namespace TickBudget

section Layer
variable {X ι : Type*} (erase noise : ι → X → X) (S : X → ℝ)

/-- Apply the noise at each listed site, the last-listed site first. -/
def noisy : List ι → X → X
  | [], x => x
  | i :: is, x => noise i (noisy is x)

/-- Erase the phase at each listed site. -/
def erased : List ι → X → X
  | [], x => x
  | i :: is, x => erase i (erased is x)

/-- The entropy a complete wash of one site would add. -/
def defect (i : ι) (x : X) : ℝ := S (erase i x) - S x

/-- The entropy a complete wash of all listed sites would add. -/
def coherence (ids : List ι) (x : X) : ℝ := S (erased erase ids x) - S x

variable {erase noise S}

theorem erased_noise (comm : ∀ i j x, erase i (noise j x) = noise j (erase i x)) (j : ι) :
    ∀ (ids : List ι) (x : X), erased erase ids (noise j x) = noise j (erased erase ids x)
  | [], _ => rfl
  | i :: is, x => by simp only [erased, erased_noise comm j is x, comm]

theorem erased_noisy (fix : ∀ i x, erase i (noise i x) = erase i x)
    (comm : ∀ i j x, erase i (noise j x) = noise j (erase i x)) :
    ∀ (ids : List ι) (x : X), erased erase ids (noisy noise ids x) = erased erase ids x
  | [], _ => rfl
  | i :: is, x => by
    simp only [erased, noisy, erased_noise comm i is, fix, erased_noisy fix comm is x]

theorem coherence_noise_le (comm : ∀ i j x, erase i (noise j x) = noise j (erase i x))
    (other : ∀ i j x, defect erase S i (noise j x) ≤ defect erase S i x) (j : ι) :
    ∀ (ids : List ι) (x : X), coherence erase S ids (noise j x) ≤ coherence erase S ids x
  | [], x => by simp [coherence, erased]
  | i :: is, x => by
    have h1 := other i j (erased erase is x)
    have h2 := coherence_noise_le comm other j is x
    simp only [coherence, defect, erased, erased_noise comm j is] at h1 h2 ⊢
    linarith

/-- Coq `TensorLayer.tensorizes`: a layer keeps at most the fraction `r` of the coherence. -/
theorem tensorizes (fix : ∀ i x, erase i (noise i x) = erase i x)
    (comm : ∀ i j x, erase i (noise j x) = noise j (erase i x))
    (other : ∀ i j x, defect erase S i (noise j x) ≤ defect erase S i x)
    {r : ℝ} (hr : 0 ≤ r) (local_bound : ∀ i x, defect erase S i (noise i x) ≤ r * defect erase S i x) :
    ∀ (ids : List ι) (x : X), coherence erase S (ids) (noisy noise ids x) ≤ r * coherence erase S ids x
  | [], x => by simp [coherence, erased, noisy]
  | i :: is, x => by
    have e : erased erase is (noisy noise (i :: is) x) = noise i (erased erase is x) := by
      simp only [noisy, erased_noise comm i is, erased_noisy fix comm is x]
    have h1 := local_bound i (erased erase is x)
    have h2 := coherence_noise_le comm other i is (noisy noise is x)
    have h3 := tensorizes fix comm other hr local_bound is x
    have split (y : X) : coherence erase S (i :: is) y =
        defect erase S i (erased erase is y) + coherence erase S is y := by
      simp only [coherence, defect, erased]; ring
    rw [split, split, e]
    simp only [noisy] at h2 ⊢
    nlinarith

/-- Coq `TensorLayer.layer_gain`: a layer adds at least `(1-r)` times the coherence it finds. -/
theorem layer_gain (fix : ∀ i x, erase i (noise i x) = erase i x)
    (comm : ∀ i j x, erase i (noise j x) = noise j (erase i x))
    (other : ∀ i j x, defect erase S i (noise j x) ≤ defect erase S i x)
    {r : ℝ} (hr : 0 ≤ r) (local_bound : ∀ i x, defect erase S i (noise i x) ≤ r * defect erase S i x)
    (ids : List ι) (x : X) :
    (1 - r) * coherence erase S ids x ≤ S (noisy noise ids x) - S x := by
  have h := tensorizes fix comm other hr local_bound ids x
  have e := erased_noisy fix comm ids x
  simp only [coherence, e] at h ⊢
  nlinarith

end Layer

/-- Coq `RealBudget.ticks_bound`. -/
theorem ticks_bound (S1 C C1 : ℕ → ℝ) (T : ℕ) (M ell a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (gain : ∀ j < T, S1 j + C j - C1 j ≤ S1 (j+1))
    (noise : ∀ j < T, C1 j ≤ a * C j)
    (read : ∀ j < T, ell ≤ C1 j) (cap : S1 T ≤ M) :
    (1 - a) * T * ell ≤ a * (M - S1 0) := by
  have total : ∀ j ≤ T, (1 - a) * j * ell ≤ a * (S1 j - S1 0) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj' : j < T := hj
      have i1 := ih hj'.le
      have g := mul_le_mul_of_nonneg_left (gain j hj') ha0
      have r := mul_le_mul_of_nonneg_left (read j hj') (sub_nonneg.2 ha1)
      have nz := noise j hj'
      push_cast
      nlinarith
  have t := total T le_rfl
  have c := mul_le_mul_of_nonneg_left cap ha0
  linarith

/-- Coq `one_bit_readout`, in nats: a readout score `F ≥ 1/2` against a
    comparison score `0 < v ≤ 1/2` costs at least `log 2 - h(F)`. -/
theorem one_bit_cost {F v : ℝ} (hF : 1/2 ≤ F) (hF1 : F ≤ 1) (hv : 0 < v) (hv2 : v ≤ 1/2) :
    log 2 - binEntropy F ≤ F * (log F - log v) + (1 - F) * (log (1 - F) - log (1 - v)) := by
  have hv1 : 0 < 1 - v := by linarith
  have a := log_le_sub_one_of_pos (show 0 < 2 * v by linarith)
  have b := log_le_sub_one_of_pos (show 0 < 2 * (1 - v) by linarith)
  rw [log_mul two_ne_zero hv.ne'] at a
  rw [log_mul two_ne_zero hv1.ne'] at b
  have a' := mul_le_mul_of_nonneg_left a (show 0 ≤ F by linarith)
  have b' := mul_le_mul_of_nonneg_left b (show 0 ≤ 1 - F by linarith)
  rw [binEntropy, log_inv, log_inv]
  nlinarith

/-- Coq `k_bit_readout`, in nats: against a comparison score `0 < v ≤ 2⁻ᵏ` a
    readout score `F` costs at least `k F log 2 - h(F)`. -/
theorem k_bit_cost (k : ℕ) {F v : ℝ} (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hv : 0 < v) (hv1 : v ≤ 1)
    (hvk : v ≤ ((2:ℝ)^k)⁻¹) :
    k * F * log 2 - binEntropy F ≤
      F * (log F - log v) + (1 - F) * (log (1 - F) - log (1 - v)) := by
  have lv : log v ≤ -(k * log 2) := by
    have := log_le_log hv hvk
    rwa [log_inv, log_pow] at this
  have l1 : log (1 - v) ≤ 0 := log_nonpos (by linarith) (by linarith)
  have a := mul_le_mul_of_nonneg_left lv hF0
  have b := mul_le_mul_of_nonneg_left l1 (show 0 ≤ 1 - F by linarith)
  rw [binEntropy, log_inv, log_inv]
  nlinarith

end TickBudget

/-- info: 'TickBudget.layer_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TickBudget.layer_gain

/-- info: 'TickBudget.ticks_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TickBudget.ticks_bound

/-- info: 'TickBudget.one_bit_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TickBudget.one_bit_cost

/-- info: 'TickBudget.k_bit_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TickBudget.k_bit_cost
