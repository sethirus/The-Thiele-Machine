import FirstDay

/- The actual reader in "One morning". Its rule depends on the
   encoded state and decoder. It works for every noise parameter. -/
noncomputable section
open PairTest Majority MaskRound Finset SealedMemory Joined
namespace ProxyCard
set_option maxRecDepth 4096
variable {n : ℕ} (x : MState (WidthTest.Space n)) (D : CPTPMap (Wire n) Safe)

def ring (m : Word n) : Prob :=
  ⟨1-get x D (flip m), by
    have a : 0 ≤ get x D (flip m) ∧ get x D (flip m) ≤ 1 :=
      ((QuantumMemory.targetRead (pairs Safe)).measure
        (((CPTPMap.id (dIn := Safe)).prod D) (((CPTPMap.id (dIn := Safe)).prod (flip m)) x)) true).2
    exact ⟨sub_nonneg.mpr a.2, sub_le_self _ a.1⟩⟩

theorem score (p : Prob) :
    Watch.chance (ring x D) (Mask.noisy p (Rivals.zeros n)) =
      1-get x D (boxNoise p (List.finRange n)) := by
  rw [Watch.chance,total]
  simp only [Rivals.from_zeros,ring,sub_mul,one_mul,sum_sub_distrib,Mask.total]
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

def card : Alarm.Card where
  n := n
  start := Rivals.zeros n
  ask := ring x D
  detects := by
    have e := score x D Mask.fair
    simp only [Watch.chance,Mask.blank] at e
    rw [e]
    have b : MaskRound.get x D (boxNoise Mask.fair (List.finRange n)) ≤ 1/2 := MaskRound.washed x D
    linarith only [b]

theorem copy (enc : CPTPMap Safe (Wire n)) (Φ : ℕ → CPTPMap (Wire n) (Wire n)) :
    ∃ a : Alarm.Card, a.n = n ∧ ∀ p : Prob,
      Alarm.falseAlarm p a = 1 - readout p Φ (start enc) D 1 := by
  refine ⟨card (start enc) (D ∘ₘ Φ 0),rfl,fun p => ?_⟩
  have eq := score (start enc) (D ∘ₘ Φ 0) p
  rw [MaskRound.get, Round.score, SealedMemory.prod_comp, CPTPMap.compose_eq, joint_noise] at eq
  rw [readout,run_succ]
  exact eq

#print axioms score
#print axioms copy
end ProxyCard
