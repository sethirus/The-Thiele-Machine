import Round
import Store
import PairTest

/- Follow the actual joint channel. Conditional on a good pattern,
   the logical qubit is intact and the next experiment starts with
   the correct blank slot. On a bad pattern use just nonnegativity. -/
noncomputable section
open scoped Matrix ComplexOrder MatrixMap
open Majority Vote Finset Bank Move Store Round SealedMemory
namespace Guarantee
variable {l m u h n : ℕ}

def input := MState.pure (pairs Bit)

theorem sure : ((QuantumMemory.targetRead (pairs Bit)).measure input true : ℝ) = 1 := by
  rw [input, QuantumMemory.target_probability, MState.exp_val,
    HermitianMat.inner_eq_re_trace, MState.mat_M, MState.pure_mul_self]
  exact (MState.pure (pairs Bit)).tr

theorem before (p : Prob) (Φ : ℕ → CPTPMap (Wire n) (Wire n)) (j k : ℕ) :
    later p Φ j (k+1) = later p Φ (j+1) k ∘ₘ tick p Φ j := by
  induction k with
  | zero => simp [later]
  | succ k ih =>
    rw [later, ih, later, CPTPMap.compose_assoc, show j+(k+1) = j+1+k by omega]

theorem average (odd : Odd l) (d : Wire m) (p : Prob) (D : CPTPMap (Wire (l+m)) Bit)
    (k : ℕ)
    (good : ∀ s, (vote odd s).1 = false →
      1 - k * Majority.failure p l ≤ score D (packet odd d s input)) :
    1 - ((k:ℝ)+1) * Majority.failure p l ≤
      score D (((CPTPMap.id (dIn := Bit)).prod (noiseAll p (l+m))) (packet odd d ∅ input)) := by
  rw [exact_score]
  have q : 0 ≤ Majority.failure p l := by
    have h := p.2
    exact sum_nonneg fun i _ => mul_nonneg (pow_nonneg h.1 _) (pow_nonneg (sub_nonneg.mpr h.2) _)
  let r := 1 - k * Majority.failure p l
  calc
    _ = (∑ s ∈ (univ : Word l).powerset, weight p s)*r -
        ∑ s ∈ (univ : Word l).powerset, if (vote odd s).1 then weight p s else 0 := by
      rw [mass, probability]
      unfold r
      ring
    _ ≤ _ := by
      rw [sum_mul, ← sum_sub_distrib]
      apply sum_le_sum
      intro s _
      have w : 0 ≤ weight p s :=
        mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _)
      cases e : (vote odd s).1
      · simp only [Bool.false_eq_true, if_false, sub_zero]
        exact mul_le_mul_of_nonneg_left (good s e) w
      · simp only [if_true]
        rw [← mul_sub_one]
        apply mul_le_mul_of_nonneg_left _ w
        refine le_trans ?_ (show 0 ≤ score D (packet odd d s input) from
          ((QuantumMemory.targetRead (pairs Bit)).measure
            (((CPTPMap.id (dIn := Bit)).prod D) (packet odd d s input)) true).2.1)
        unfold r
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) q]

def endMap (odd : Odd l) (L : Layout l m u h) (p : Prob) (j k : ℕ) :=
  final odd m ∘ₘ later p (controls odd L) j k

set_option maxRecDepth 4096 in
theorem step (odd : Odd l) (L : Layout l m u h) (p : Prob) (j k : ℕ)
    (ρ : MState (Bit × Wire (l+m))) :
    score (endMap odd L p j (k+1)) ρ =
      score (endMap odd L p (j+1) k ∘ₘ controls odd L j)
        (((CPTPMap.id (dIn := Bit)).prod (noiseAll p (l+m))) ρ) := by
  unfold score endMap
  rw [before, tick, ← CPTPMap.compose_assoc, ← CPTPMap.compose_assoc, SealedMemory.prod_comp _ _,
    CPTPMap.compose_eq]
  rw [noiseAll]

set_option maxRecDepth 4096 in
theorem rounds (odd : Odd l) (L : Layout l m u h) (p : Prob) (k j : ℕ)
    (time : j+k = u) (d : Wire m) (ready : fresh odd L j d) :
    1 - ((k:ℝ)+1)*Majority.failure p l ≤
      score (endMap odd L p j (k+1)) (packet odd d ∅ input) := by
  induction k generalizing j d with
  | zero =>
    have hj : j = u := by omega
    subst j
    rw [step]
    apply average
    intro s ok
    rw [last, CPTPMap.compose_id, endMap, later, CPTPMap.compose_id, score, packet,
      ← CPTPMap.compose_eq, ← SealedMemory.prod_comp]
    unfold put
    rw [return_bit odd s d ok, prod_id, CPTPMap.id_MState, sure]
    simp
  | succ k ih =>
    rw [step]
    apply average
    intro s ok
    obtain ⟨d',a,b⟩ := nextSlot ready (by omega) (vote odd s).2
    rw [score, packet, ← CPTPMap.compose_eq, ← SealedMemory.prod_comp, CPTPMap.compose_assoc]
    unfold controls put
    rw [renew odd (shift L j) ok a, SealedMemory.prod_comp, CPTPMap.compose_eq]
    rw [Nat.cast_succ]
    exact ih (j+1) (by omega) d' b

#print axioms sure
#print axioms before
#print axioms average
#print axioms step
#print axioms rounds
end Guarantee
