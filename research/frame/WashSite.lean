import WirePath

/- D is the part removed by a complete wash. A partial wash keeps a
   fraction q of that part. The quarter average includes the identity. -/
noncomputable section
open Matrix PauliBuilt WireWeights ShiftedGain BlockEnergy
open scoped MatrixOrder ComplexOrder
namespace WashSite
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

structure Lin (D : Mat → Mat) : Prop where
  sum : ∀ X Y, D (X + Y) = D X + D Y
  scale : ∀ (q : ℝ) X, D (q • X) = q • D X

omit [Fintype n] [DecidableEq n] in
lemma Lin.zero {D : Mat → Mat} (l : Lin D) : D 0 = 0 := by
  simpa using l.scale 0 0

structure Site (D : Mat → Mat) : Prop where
  kind : Family D
  threeTerms : ∃ P Q R : Mat, D = three P Q R
  again : ∀ X, D (D X) = D X

def wash (D : Mat → Mat) (q : ℝ) (X : Mat) := X + (q-1) • D X

lemma linear {D : Mat → Mat} (h : Family D) : Lin D := by
  induction h with
  | basic r =>
    constructor
    · intro X Y
      rw [Matrix.mul_add, Matrix.add_mul]
      abel
    · intro q X
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  | add _ _ i j =>
    constructor
    · intro X Y
      rw [i.sum, j.sum]
      abel
    · intro q X
      rw [i.scale, j.scale, smul_add]
  | quarter _ i =>
    constructor
    · intro X Y
      rw [i.sum, smul_add]
    · intro q X
      rw [i.scale, smul_comm]

lemma symmetric {D : Mat → Mat} (h : Family D) (X Y : Mat) :
    pair (D X) Y = pair X (D Y) := by
  induction h with
  | @basic W r =>
    rw [leftSub, rightSub]
    congr 1
    simp only [pair, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc W, Matrix.mul_assoc W, trace_mul_comm W]
    simp only [Matrix.mul_assoc, r.1]
  | add _ _ i j =>
    rw [swap, plus, swap Y, swap Y, i, j, plus]
  | quarter _ i =>
    rw [swap, BlockEnergy.scale, swap Y, i, BlockEnergy.scale]

theorem coin {D : Mat → Mat} (h : Site D) {X : Mat} (p : X.PosSemidef) :
    (X - D X).PosSemidef := by
  obtain ⟨P,Q,R,e⟩ := h.threeTerms
  rw [e]
  have eq : X - three P Q R X =
      (4⁻¹ : ℝ) • (X + P*X*Pᴴ + Q*X*Qᴴ + R*X*Rᴴ) := by
    unfold three
    module
  rw [eq]
  exact (((p.add (p.mul_mul_conjTranspose_same P)).add
    (p.mul_mul_conjTranspose_same Q)).add (p.mul_mul_conjTranspose_same R)).smul (by norm_num)

omit [Fintype n] [DecidableEq n] in
lemma mix (D : Mat → Mat) (q : ℝ) (X : Mat) :
    wash D q X = q • X + (1-q) • (X-D X) := by
  unfold wash
  module

theorem strict {D : Mat → Mat} (h : Site D) {X : Mat} (p : X.PosDef)
    {q : ℝ} (a : 0 < q) (b : q ≤ 1) : (wash D q X).PosDef := by
  rw [mix]
  exact (p.smul a).add_posSemidef ((coin h p.posSemidef).smul (sub_nonneg.mpr b))

theorem twice {D : Mat → Mat} (h : Site D) (q r : ℝ) (X : Mat) :
    wash D q (wash D r X) = wash D (q*r) X := by
  have l := linear h.kind
  simp only [wash, l.sum, l.scale, h.again]
  module

end WashSite
#print axioms WashSite.linear
#print axioms WashSite.symmetric
#print axioms WashSite.coin
#print axioms WashSite.strict
#print axioms WashSite.twice
