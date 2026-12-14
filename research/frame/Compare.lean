import Dial
import Tilt

noncomputable section
open scoped ComplexOrder RealInnerProductSpace
open QuantumMemory SealedMemory HermitianMat Bend Secant Squeeze Dial
namespace Compare
variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]

theorem fixed (b : A → Bool) (x : MState A) (p : Prob) :
    phase p b (bitPinch b x) = bitPinch b x := by
  rw [← pinch_phase_comm, pinch_after_phase]

theorem cost (b : A → Bool) (x : MState A) (p : Prob) :
    (qRelativeEnt (phase p b x) (bitPinch b x)).toEReal =
      ((Sᵥₙ (bitPinch b x) - Sᵥₙ (phase p b x) : ℝ) : EReal) := by
  have e : (qRelativeEnt (phase p b x) (bitPinch b (phase p b x))).toEReal =
      ((Sᵥₙ (bitPinch b (phase p b x)) - Sᵥₙ (phase p b x) : ℝ) : EReal) :=
    coherence_cost _ _
  rwa [pinch_after_phase] at e

theorem measured (b : A → Bool) (x : MState A) (p : Prob) :
    (qRelativeEnt (phase p b x) (bitPinch b x)).toEReal ≤
      ((Sᵥₙ (bitPinch b x)-Sᵥₙ x : ℝ) : EReal) := by
  have a := sandwichedRenyiEntropy_DPI_eq_one x (bitPinch b x) (phase p b)
  change qRelativeEnt (phase p b x) (phase p b (bitPinch b x)) ≤ qRelativeEnt x (bitPinch b x) at a
  rw [fixed] at a
  exact (EReal.coe_ennreal_le_coe_ennreal_iff.mpr a).trans_eq (coherence_cost _ _)

theorem gain (b : A → Bool) (x : MState A) (p : Prob) :
    0 ≤ Sᵥₙ (bitPinch b x) - Sᵥₙ (phase p b x) := by
  have h := (cost b x p).symm
  have e : (0 : EReal) ≤ (qRelativeEnt (phase p b x) (bitPinch b x)).toEReal := by exact_mod_cast bot_le
  rw [← h] at e
  exact_mod_cast e

theorem start (b : A → Bool) (x : MState A) :
    x.M ≤ (2:ℝ) • (bitPinch b x).M := by
  have a := (Site.turn b x).nonneg
  rw [← (Site.endpoints 1 b x).2.1] at a
  exact sub_nonneg.mp (a.trans_eq (by module))

theorem first (b : A → Bool) (x y : MState A) (pos : y.M.mat.PosDef)
    (pos' : (Site.turn b y).M.mat.PosDef) {t u : ℝ} (ht : 0 < t) (ut : t ≤ u) (ui : u ≤ 1) :
    let M := (bitPinch b y).M
    let R := bitPinch b x
    let V := Dial.delta b y
    u*⟪x.M,L M V t⟫ ≤ Sᵥₙ R - Sᵥₙ x + 2*⟪R.M,debt M V t u⟫ := by
  intro M R V
  obtain ⟨p,q⟩ := ends b y pos pos'
  have h := ht.le.trans ut
  let B := phase (dial u h ui) b y
  have z : B.M = M+u • V := (position b y h ui).1
  have k : B.M.mat.PosDef := by rw [z]; exact (even p q h ui).1
  have a : qRelativeEnt R (bitPinch b B) ≤ qRelativeEnt x B :=
    sandwichedRenyiEntropy_DPI_eq_one x B (bitPinch b)
  unfold B at a
  rw [pinch_after_phase] at a
  have c := EReal.coe_ennreal_le_coe_ennreal_iff.mpr a
  rw [score _ _ (Arc.mid p q),score _ _ k] at c
  have d := EReal.coe_le_coe_iff.mp c
  have e := HermitianMat.inner_mono' (low p q ht ut ui) (start b x)
  rw [real_inner_smul_left] at e
  apply le_trans _ (add_le_add_right e _)
  rw [debt,inner_sub_right,inner_add_right,real_inner_smul_right,Dial.blind b x y pos pos']
  rw [show (phase (dial u h ui) b y).M = M+u • V from z] at d
  linarith

theorem both (b : A → Bool) (x y : MState A) (pos : y.M.mat.PosDef)
    (pos' : (Site.turn b y).M.mat.PosDef) {t s : ℝ} (ht : 0 < t) (ts : t ≤ s) (si : s ≤ 1) :
    let M := (bitPinch b y).M
    let R := bitPinch b x
    let V := Dial.delta b y
    let P := phase (dial s (ht.le.trans ts) si) b
    (-s^2)*⟪x.M,L M V t⟫ + ⟪(P x).M,debt M V t s⟫ ≤
      (-Sᵥₙ x - ⟪x.M,y.M.log⟫) - (-Sᵥₙ R - ⟪R.M,M.log⟫) := by
  intro M R V P
  obtain ⟨p,q⟩ := ends b y pos pos'
  have h := ht.le.trans ts
  have z : (P y).M = M+s • V := (position b y h si).1
  have k : (P y).M.mat.PosDef := by rw [z]; exact (even p q h si).1
  have a : qRelativeEnt (P x) (P y) ≤ qRelativeEnt x y :=
    sandwichedRenyiEntropy_DPI_eq_one x y P
  have c := EReal.coe_ennreal_le_coe_ennreal_iff.mpr a
  rw [score _ _ k,score _ _ pos] at c
  have d := EReal.coe_le_coe_iff.mp c
  have i : ⟪(P x).M,L M V t⟫ = s*⟪x.M,L M V t⟫ := by
    rw [(position b x h si).1,Dial.delta,inner_add_left,real_inner_smul_left,inner_sub_left,
        Squeeze.blind (Dial.pairs b x y pos pos' ht.le (ts.trans si)), zero_add,sub_zero]
  have j : ⟪(P x).M,M.log⟫ = ⟪R.M,M.log⟫ := by
    rw [Dial.blind b (P x) y pos pos',pinch_after_phase]
  have l : 0 ≤ Sᵥₙ R - Sᵥₙ (P x) := gain b x _
  rw [debt,inner_sub_right,inner_add_right,real_inner_smul_right,i,j,← z]
  linarith
#print axioms first
#print axioms both
end Compare
