import AllWires
import TraceWeights

/- The identity contributes zero. The three remaining conjugations
   receive a quarter each. The signed swap becomes a reflection after
   multiplication by i, which does not change its conjugation. -/
noncomputable section
open Matrix ShiftedGain TraceWeights BlockEnergy PauliBuilt CornerGain SliceGain TwoCopies
namespace WireWeights
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "Big" => Matrix (n ⊕ n) (n ⊕ n) ℂ

inductive Family : (Mat → Mat) → Prop where
  | basic {W : Mat} : Reflect W → Family (fun Y => Y - W*Y*Wᴴ)
  | add {L M} : Family L → Family M → Family (fun Y => L Y + M Y)
  | quarter {L} : Family L → Family (fun Y => (4⁻¹ : ℝ) • L Y)

theorem skew {W : Mat} (h : Wᴴ = -W) (k : W*W = -1) :
    Family (fun Y => Y - W*Y*Wᴴ) := by
  have r : Reflect (Complex.I • W) := by
    constructor
    · simp [conjTranspose_smul, h]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, k]
      simp
  simpa only [phase] using Family.basic r

lemma group {P Q R : Mat} (a : Reflect P) (b : Qᴴ = -Q) (c : Q*Q = -1)
    (d : Reflect R) : Family (three P Q R) :=
  .quarter (.add (.add (.basic a) (skew b c)) (.basic d))

theorem start : Family bit := by
  rw [single_eq]
  apply group
  all_goals
    try unfold Reflect
  all_goals try constructor
  all_goals
    ext i j
    cases i <;> cases j <;> simp [tile, Matrix.mul_apply]

theorem extra : Family (fresh : Big → Big) := by
  rw [appended_eq]
  apply group
  all_goals
    simp [Reflect, both, fromBlocks_conjTranspose, fromBlocks_multiply,
      fromBlocks_neg, ← fromBlocks_one]

theorem carry {L : Mat → Mat} (h : Family L) : Family (old L) := by
  induction h with
  | @basic W r =>
    have eq : old (fun Y => Y - W*Y*Wᴴ) =
        fun Y => Y - both W W * Y * (both W W)ᴴ := by
      funext Y
      rw [← fromBlocks_toBlocks Y]
      simp [old, both, fromBlocks_conjTranspose, fromBlocks_multiply, sub_eq_add_neg,
        fromBlocks_add, fromBlocks_neg]
    rw [eq]
    apply Family.basic
    simp [Reflect, both, fromBlocks_conjTranspose, fromBlocks_multiply, r.1, r.2]
  | @add L M _ _ i j =>
    have eq : old (fun Y => L Y + M Y) = fun Y => old L Y + old M Y := by
      funext Y
      simp [old, fromBlocks_add]
    rw [eq]
    exact .add i j
  | @quarter L _ i =>
    have eq : old (fun Y => (4⁻¹ : ℝ) • L Y) = fun Y => (4⁻¹ : ℝ) • old L Y := by
      funext Y
      simp [old, fromBlocks_smul]
    rw [eq]
    exact .quarter i

theorem full (k : ℕ) : Family (AllWires.box k).L := by
  induction k with
  | zero => exact start
  | succ k ih => exact Family.add (carry ih) extra

theorem weights (U : unitary Mat) {L : Mat → Mat} (h : Family L) :
    Represents U L := by
  induction h with
  | basic hw => exact TraceWeights.change U hw
  | add _ _ i j =>
    obtain ⟨a, ha, fa⟩ := i
    obtain ⟨b, hb, fb⟩ := j
    refine ⟨fun p => a p + b p, fun p => add_nonneg (ha p) (hb p), ?_⟩
    intro x y
    simp only [BlockEnergy.plus, fa, fb, add_mul, Finset.sum_add_distrib]
  | quarter _ i =>
    obtain ⟨a, ha, fa⟩ := i
    refine ⟨fun p => 4⁻¹ * a p, fun p => mul_nonneg (by norm_num) (ha p), ?_⟩
    intro x y
    simp only [BlockEnergy.scale, fa, Finset.mul_sum, mul_assoc]

theorem normalized {L : Mat → Mat} (h : Family L) (U : unitary Mat) :
    ∃ w : n × n → ℝ, (∀ p, 0 ≤ w p) ∧ ∀ x y : n → ℝ,
      pair (copy U x) (L (copy U y)) / Fintype.card n =
        ∑ p : n × n, w p * (diff x p * diff y p) := by
  obtain ⟨a, ha, f⟩ := weights U h
  refine ⟨fun p => a p / Fintype.card n, fun p => div_nonneg (ha p) (by positivity), ?_⟩
  intro x y
  simp only [f, div_mul_eq_mul_div, Finset.sum_div]

end WireWeights
#print axioms WireWeights.skew
#print axioms WireWeights.start
#print axioms WireWeights.extra
#print axioms WireWeights.carry
#print axioms WireWeights.full
#print axioms WireWeights.weights
#print axioms WireWeights.normalized
