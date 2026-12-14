import Exchange

/- Keep the two possible logical states all the way to the Bell test.
   This also works if some notes are retained inside the memory. -/
noncomputable section
open scoped Matrix MatrixMap
open Majority Vote Finset Bank Move Round SealedMemory Guarantee NextVote Exchange
namespace Parity
variable {l m u : ℕ} (odd : Odd l)
  (Φ : ℕ → CPTPMap (Wire (l+m)) (Wire (l+m)))

abbrev Input := MState (Bit × Bit)

def other (x : Input) := ((CPTPMap.id (dIn := Bit)).prod exchange) x

theorem twice (x : Input) : other (other x) = x := by
  rw [other,other,← CPTPMap.compose_eq,← SealedMemory.prod_comp,back,prod_id,CPTPMap.id_MState]

def hit (x : Input) : ℝ := (QuantumMemory.targetRead (pairs Bit)).measure x true

def chance (q : ℝ) (k : ℕ) (x : Input) :=
  (1 + (1-2*q)^k)/2 * hit x + (1 - (1-2*q)^k)/2 * hit (other x)

theorem zero (q : ℝ) (x : Input) : chance q 0 x = hit x := by
  unfold chance
  ring

theorem add (p : ℝ) (k : ℕ) (x : Input) :
    (∑ s ∈ (univ : Word l).powerset, weight p s *
      (if (vote odd s).1 then chance (Majority.failure p l) k (other x)
       else chance (Majority.failure p l) k x)) = chance (Majority.failure p l) (k+1) x := by
  let a := chance (Majority.failure p l) k x
  let b := chance (Majority.failure p l) k (other x)
  have h (s : Word l) :
      weight p s * (if (vote odd s).1 then b else a) =
      weight p s * a + (if (vote odd s).1 then weight p s else 0) * (b-a) := by
    split <;> ring
  change (∑ s ∈ (univ : Word l).powerset, weight p s * (if (vote odd s).1 then b else a)) = _
  simp_rw [h, sum_add_distrib, ← sum_mul, mass, probability]
  unfold a b chance
  rw [twice,pow_succ]
  ring

set_option maxRecDepth 4096 in
theorem rounds (good : passes odd Φ u) (p : Prob) (k j : ℕ)
    (time : j+k = u) (d : Wire m) (ready : NoteSwap.ready (l-1) j d) (x : Input) :
    score (finish odd Φ p j (k+1)) (packet odd d ∅ x) =
      chance (Majority.failure p l) (k+1) x := by
  induction k generalizing j d x with
  | zero =>
    have hj : j = u := by omega
    subst j
    rw [NextVote.step,exact_score,← add odd]
    apply sum_congr rfl
    intro s _
    rw [good.1, CPTPMap.compose_id, NextVote.finish, later, CPTPMap.compose_id, score, packet,
      ← CPTPMap.compose_eq, ← SealedMemory.prod_comp, zero, zero]
    cases h : (vote odd s).1
    · rw [put, return_bit odd s d h, prod_id, CPTPMap.id_MState]
      rfl
    · rw [Exchange.last odd s d h]
      rfl
  | succ k ih =>
    rw [NextVote.step,exact_score,← add odd]
    apply sum_congr rfl
    intro s _
    rw [score, packet, ← CPTPMap.compose_eq, ← SealedMemory.prod_comp, CPTPMap.compose_assoc]
    cases h : (vote odd s).1
    · obtain ⟨v,n,e⟩ := good.2 j (by omega) d ready s h
      rw [e,SealedMemory.prod_comp,CPTPMap.compose_eq]
      exact congrArg (fun r => weight p s * r) (ih (j+1) (by omega) v n x)
    · obtain ⟨v,n,e⟩ := bad odd Φ good j (by omega) d ready s h
      rw [e,SealedMemory.prod_comp,CPTPMap.compose_eq,SealedMemory.prod_comp,CPTPMap.compose_eq]
      exact congrArg (fun r => weight p s * r) (ih (j+1) (by omega) v n (other x))

#print axioms twice
#print axioms zero
#print axioms add
#print axioms rounds
theorem lower (q : ℝ) (k : ℕ) (hq : 0 ≤ q) (le : q ≤ 1) :
    (1+(1-2*q)^k)/2 ≤ chance q k input := by
  have e : hit input = 1 := sure
  have f : 0 ≤ hit (other input) :=
    ((QuantumMemory.targetRead (pairs Bit)).measure (other input) true).2.1
  have g : (1-2*q)^k ≤ 1 := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [chance,e,mul_one]
  exact le_add_of_nonneg_right (mul_nonneg (by linarith) f)

set_option maxRecDepth 4096 in
theorem protocol (odd : Odd l) (p : Prob) (u : ℕ)
    (lo : 0 ≤ Majority.failure p l) (hi : Majority.failure p l ≤ 1) :
    RefillRun.can p l (u*(l-1)) (u+1)
      ((1+(1-2*Majority.failure p l)^(u+1))/2) := by
  obtain ⟨F,bill,good,c,s⟩ := RefillRun.fixed odd u 0
  let d : Wire 0 := fun _ => false
  refine ⟨put odd d ∅,F,final odd 0,bill,c,by rw [s,Nat.sub_zero],?_⟩
  have h := rounds odd F good p u 0 (Nat.zero_add _) d (fun _ _ => rfl) input
  unfold score finish at h
  rw [SealedMemory.prod_comp, CPTPMap.compose_eq] at h
  have e := run_add (p := p) (Φ := F) (ρ₀ := packet odd d ∅ input) 0 (u+1)
  rw [Nat.zero_add, run] at e
  rw [← e] at h
  exact (lower _ _ lo hi).trans_eq h.symm

#print axioms lower
#print axioms protocol
end Parity
