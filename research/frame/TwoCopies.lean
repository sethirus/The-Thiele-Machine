import BlockStep

/- Compare the off-diagonal corner with its two positive copies.
   The pointwise inequality is the nonnegative square of a difference
   of matrices, after weighting both coordinate axes. -/
noncomputable section
open Matrix ShiftedGain AxesGain CrossGain CornerAxes ContinuousGain BlockEnergy BlockEntropy
open scoped ComplexOrder MatrixOrder
namespace TwoCopies
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

inductive Built : (Mat → Mat) → Prop where
  | change (W : Mat) : Built (fun X => X - W * X * Wᴴ)
  | add {L M} : Built L → Built M → Built (fun X => L X + M X)
  | weight {L} (r : ℝ) : 0 ≤ r → Built L → Built (fun X => r • L X)

omit [DecidableEq n] in
lemma square (P Q : Mat) : 2 * pair P Q ≤ pair P P + pair Q Q := by
  have k : 0 ≤ pair (P-Q) (P-Q) :=
    (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (P-Q)).trace_nonneg).1
  rw [leftSub, rightSub, rightSub, swap Q P] at k
  linarith

omit [DecidableEq n] in
lemma weighted (J R S : Mat) (h : Jᴴ = J) :
    pair (J*J) (R * (J*J) * Sᴴ) = pair (J*S*J) (J*R*J) := by
  simp only [pair, conjTranspose_mul, h, Matrix.mul_assoc]
  rw [trace_mul_comm J (Sᴴ * _), Matrix.mul_assoc, trace_mul_comm Sᴴ,
    Matrix.mul_assoc]
  simp only [Matrix.mul_assoc]

lemma read {X J : Mat} (U V : unitary Mat)
    (e : cross U V X = J*J) (h : Jᴴ = J) (W : Mat) :
    pair X (X - W*X*Wᴴ) =
      pair (J*J) (J*J) - pair (J*axes V W*J) (J*axes U W*J) := by
  have a : axes V Wᴴ = (axes V W)ᴴ := by
    rw [← Matrix.star_eq_conjTranspose, map_star, Matrix.star_eq_conjTranspose]
  rw [rightSub, ← iso U V X X, ← iso U V X (W*X*Wᴴ), CrossGain.right,
      CrossGain.left, e, a, weighted J _ _ h]

theorem compare {X A B J : Mat} (U V : unitary Mat)
    (x : cross U V X = J*J) (a : cross U U A = J*J) (b : cross V V B = J*J)
    (h : Jᴴ = J) {L : Mat → Mat} (built : Built L) :
    pair A (L A) + pair B (L B) ≤ 2 * pair X (L X) := by
  induction built with
  | change W =>
    rw [read U U a h, read V V b h, read U V x h]
    linarith only [square (J*axes V W*J) (J*axes U W*J)]
  | add l r i j =>
    rw [plus, plus, plus]
    linarith only [i,j]
  | weight r hr l i =>
    rw [BlockEnergy.scale, BlockEnergy.scale, BlockEnergy.scale]
    linarith only [mul_le_mul_of_nonneg_left i hr]

def copy (U : unitary Mat) (u : n → ℝ) := (axes U).symm (diagR u)

lemma copied (U : unitary Mat) (u : n → ℝ) (hu : ∀ i, 0 ≤ u i) :
    (copy U u).PosSemidef ∧ cross U U (copy U u) = diagR u := by
  have e : axes U (copy U u) = diagR u := StarAlgEquiv.apply_symm_apply _ _
  have p : (axes U (copy U u)).PosSemidef := by
    rw [e, diagR, posSemidef_diagonal_iff]
    exact fun i => Complex.zero_le_real.mpr (hu i)
  have k : IsUnit (U : Mat) := ⟨⟨_,_,U.property.2,U.property.1⟩,rfl⟩
  exact ⟨(Matrix.IsUnit.posSemidef_star_left_conjugate_iff k).mp p, e⟩

lemma same {X A : Mat} {U V W : unitary Mat} {u : n → ℝ}
    (x : cross U V X = diagR u) (a : cross W W A = diagR u) (d : ℝ) :
    H d A = H d X := by
  rw [H, H, TraceTotal.read_total x, TraceTotal.read_total a, ← iso U V X X, ← iso W W A A, x, a]

theorem arbitrary {d : ℝ} (hd : 0 < d) {L : Mat → Mat} (built : Built L)
    (pos : ∀ X : Mat, X.PosSemidef → H d X ≤ 2 * E d L X) (X : Mat) :
    H d X ≤ 2 * E d L X := by
  obtain ⟨U,V,x⟩ := choose_axes X
  have hu : ∀ i, 0 ≤ sv X i := fun _ => Real.sqrt_nonneg _
  obtain ⟨p,a⟩ := copied U (sv X) hu
  obtain ⟨q,b⟩ := copied V (sv X) hu
  let J := diagR (fun i => Real.sqrt (sv X i))
  have j : J*J = diagR (sv X) := by
    unfold J
    rw [diagR, diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (hu i)]
  have c := compare U V (x.trans j.symm) (a.trans j.symm) (b.trans j.symm) (adj _) built
  have l := pos _ p
  rw [same x a] at l
  have r := pos _ q
  rw [same x b] at r
  apply BlockGain.arbitrary l r
  unfold E
  rw [← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right c hd.le
end TwoCopies
#print axioms TwoCopies.weighted
#print axioms TwoCopies.compare
#print axioms TwoCopies.copied
#print axioms TwoCopies.arbitrary
