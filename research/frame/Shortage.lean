import Alphabet

noncomputable section
open scoped Matrix ComplexOrder RealInnerProductSpace
open Majority Alphabet QuantumMemory SealedMemory
namespace Shortage
variable {n : ℕ}

def lack (q : ProbDistribution (Word n)) :=
  ∑ s, (q s : ℝ) * (Real.log (q s) - Real.log (1/2^n))

theorem wash (q : ProbDistribution (Word n)) :
    TickBudget.erased erase (List.finRange n) (encode q) =
      encode (Mask.noisy Mask.fair q) := by
  rw [← Alphabet.channel, joint_noise]
  generalize List.finRange n = is
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [TickBudget.erased,TickBudget.noisy,ih,noise,erase,Mask.fair,half_phase]

theorem transport (q r : ProbDistribution (Word n)) :
    qRelativeEnt (encode q) (encode r) =
      qRelativeEnt (MState.ofClassical q) (MState.ofClassical r) := by
  apply le_antisymm
  · exact sandwichedRenyiEntropy_DPI_eq_one _ _ (put n)
  have e : qRelativeEnt (get n (encode q)) (get n (encode r)) ≤
      qRelativeEnt (encode q) (encode r) :=
    sandwichedRenyiEntropy_DPI_eq_one _ _ (get n)
  rwa [encode,encode,back,back] at e

theorem uniform (q : ProbDistribution (Word n)) :
    MState.ofClassical (Mask.noisy Mask.fair q) = MState.uniform := by
  apply MState.ext
  rw [MState.coe_ofClassical]
  change _ = HermitianMat.diagonal ℂ (fun _ => 1 / (Fintype.card (Word n) : ℝ))
  simp [Mask.blank,Word]

theorem exact_cost (q : ProbDistribution (Word n)) :
    Sᵥₙ (encode (Mask.noisy Mask.fair q)) - Sᵥₙ (encode q) = lack q := by
  have a := coherence_cost (encode q) (MState.ofClassical
    (fullLabel (R := Unit) (A := Vote.Wire n)))
  rw [← erased_all,wash,transport] at a
  have h : (MState.ofClassical (Mask.noisy Mask.fair q)).M.ker ≤
      (MState.ofClassical q).M.ker := by
    rw [uniform]
    letI : HermitianMat.NonSingular (MState.uniform (d := Word n)).M :=
      HermitianMat.nonSingular_of_posDef MState.uniform_posDef
    simp [HermitianMat.nonSingular_ker_bot]
  rw [qRelativeEnt_ker h,MState.coe_ofClassical,MState.coe_ofClassical,
    MatrixReadings.diag_inner] at a
  simpa only [Mask.blank,lack] using (EReal.coe_injective a).symm

theorem compare {p : Prob} (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2)
    (q : ProbDistribution (Word n)) :
    (qRelativeEnt (MState.ofClassical (Mask.noisy Mask.fair q))
      (MState.ofClassical (Mask.noisy p q))).toEReal ≤
        ((Uniform.K p * lack q : ℝ) : EReal) := by
  have a := Events.phases (Uniform.one hp half _) (encode q)
  dsimp only at a
  rwa [wash,Alphabet.channel,transport,exact_cost] at a
#print axioms transport
#print axioms exact_cost
#print axioms compare
end Shortage
