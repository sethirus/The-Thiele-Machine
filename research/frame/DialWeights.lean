import WireWeights
import ForwardDial

/- Translate the matrix estimate into the scalar quantities used on
   both sides of power zero. Fix the weights before choosing the power. -/
noncomputable section
open Matrix Real ShiftedGain CornerAxes AxesGain CrossGain ContinuousGain
open BlockEntropy BlockEnergy TwoCopies TraceWeights
namespace DialWeights
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

def power (U : unitary Mat) (x : n → ℝ) (v : ℝ) :=
  copy U (fun i => x i ^ v)

lemma half {x : ℝ} (h : 0 < x) (v : ℝ) :
    (x ^ (v/2))^2 = exp (v * log x) := by
  rw [sq, ← Real.rpow_add h, add_halves, Real.rpow_def_of_pos h, mul_comm]

theorem read (U : unitary Mat) {x : n → ℝ} (hx : ∀ i, 0 < x i) (v : ℝ) :
    H (Fintype.card n) (power U x (v/2)) = Crossing.entropy v x := by
  have d := (copied U (fun i => x i ^ (v/2))
    (fun i => (Real.rpow_pos_of_pos (hx i) _).le)).2
  unfold H power
  rw [TraceTotal.read_total d, ← iso U U, d, norm_sq]
  simp only [BlockGain.g, half (hx _), log_exp, ContinuousGain.term, Crossing.entropy,
    Crossing.tilt, Crossing.moment]
  congr 1
  rw [← mul_div_assoc, Finset.mul_sum]
  exact congrArg (fun r : ℝ => r / Fintype.card n)
    (Finset.sum_congr rfl fun i _ => by ring)

def drift (L : Mat → Mat) (U : unitary Mat) (x : n → ℝ) (v : ℝ) :=
  -(pair (power U x (v-1)) (L (copy U x)) / Fintype.card n)

theorem common {L : Mat → Mat} (h : WireWeights.Family L) (U : unitary Mat) :
    ∃ w : n × n → ℝ, (∀ p, 0 ≤ w p) ∧ ∀ (x : n → ℝ) (v : ℝ),
      E (Fintype.card n) L (power U x (v/2)) = Crossing.energy v x w ∧
      drift L U x v = Crossing.flux v x w := by
  obtain ⟨w, hw, f⟩ := WireWeights.normalized h U
  refine ⟨w, hw, fun x v => ?_⟩
  constructor
  · rw [E, power, f, Crossing.energy]
    simp only [diff, sq]
  · rw [drift, power, f, Crossing.flux, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold diff
    ring

def ready (L : Mat → Mat) :=
  ∀ U : unitary Mat, ∃ w : n × n → ℝ, (∀ p, 0 ≤ w p) ∧
    ∀ x : n → ℝ, (∀ i, 0 < x i) → ∀ v : ℝ,
      drift L U x v = Crossing.flux v x w ∧
      Crossing.entropy v x ≤ 2 * Crossing.energy v x w

theorem channel (k : ℕ) : ready (AllWires.box k).L := by
  intro U
  obtain ⟨w, hw, f⟩ := common (WireWeights.full k) U
  refine ⟨w, hw, fun x hx v => ⟨(f x v).2, ?_⟩⟩
  rw [← read U hx, ← (f x v).1]
  exact AllWires.entropy k _

end DialWeights
#print axioms DialWeights.half
#print axioms DialWeights.read
#print axioms DialWeights.common
#print axioms DialWeights.channel
