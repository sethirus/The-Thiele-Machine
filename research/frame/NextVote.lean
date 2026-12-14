import NoteSwap
import Guarantee

/- What a control needs to do on codewords to deliver the stated
   accuracy over an arbitrary number of rounds. -/
noncomputable section
open scoped Matrix MatrixMap
open Majority Vote Finset Bank Move Round SealedMemory Guarantee
namespace NextVote

variable {l m u : ℕ} (odd : Odd l)
  (Φ : ℕ → CPTPMap (Wire (l+m)) (Wire (l+m)))

def passes (u : ℕ) := Φ u = CPTPMap.id ∧
  ∀ j < u, ∀ d : Wire m, NoteSwap.ready (l-1) j d →
  ∀ s : Word l, (vote odd s).1 = false →
    ∃ d' : Wire m, NoteSwap.ready (l-1) (j+1) d' ∧
      Φ j ∘ₘ put odd d s = put odd d' ∅

def finish (p : Prob) (j k : ℕ) :=
  final odd m ∘ₘ later p Φ j k

theorem step (p : Prob) (j k : ℕ) (ρ : MState (Bit × Wire (l+m))) :
    score (finish odd Φ p j (k+1)) ρ =
      score (finish odd Φ p (j+1) k ∘ₘ Φ j)
        (((CPTPMap.id (dIn := Bit)).prod (noiseAll p (l+m))) ρ) := by
  unfold score finish
  rw [Guarantee.before, tick, ← CPTPMap.compose_assoc, ← CPTPMap.compose_assoc,
    SealedMemory.prod_comp _ _, CPTPMap.compose_eq]
  rw [noiseAll]

set_option maxRecDepth 4096 in
theorem rounds (good : passes odd Φ u) (p : Prob) (k j : ℕ)
    (time : j+k = u) (d : Wire m) (ready : NoteSwap.ready (l-1) j d) :
    1 - ((k:ℝ)+1)*Majority.failure p l ≤
      score (finish odd Φ p j (k+1)) (packet odd d ∅ input) := by
  induction k generalizing j d with
  | zero =>
    have hj : j = u := by omega
    subst j
    rw [step]
    apply average
    intro s ok
    rw [good.1, CPTPMap.compose_id, finish, later, CPTPMap.compose_id, score, packet,
      ← CPTPMap.compose_eq, ← SealedMemory.prod_comp]
    unfold put
    rw [return_bit odd s d ok, prod_id, CPTPMap.id_MState, sure]
    simp
  | succ k ih =>
    rw [step]
    apply average
    intro s ok
    obtain ⟨d',next,swap⟩ := good.2 j (by omega) d ready s ok
    rw [score, packet, ← CPTPMap.compose_eq, ← SealedMemory.prod_comp, CPTPMap.compose_assoc,
        swap, SealedMemory.prod_comp, CPTPMap.compose_eq, Nat.cast_succ]
    exact ih (j+1) (by omega) d' next

set_option maxRecDepth 4096 in
theorem target (good : passes odd Φ u) (p : Prob) :
    let enc := put odd (fun _ : Fin m => false) ∅
    1 - ((u:ℝ)+1)*Majority.failure p l ≤
      PairTest.readout p Φ (((CPTPMap.id (dIn := Bit)).prod enc) input) (final odd m) (u+1) := by
  let d : Wire m := fun _ => false
  have h := rounds odd Φ good p u 0 (Nat.zero_add _) d (fun _ _ => rfl)
  unfold score finish at h
  rw [SealedMemory.prod_comp, CPTPMap.compose_eq] at h
  have e := run_add (p := p) (Φ := Φ) (ρ₀ := packet odd d ∅ input) 0 (u+1)
  rw [Nat.zero_add, run] at e
  rw [← e] at h
  exact h

#print axioms step
#print axioms rounds
#print axioms target
end NextVote
