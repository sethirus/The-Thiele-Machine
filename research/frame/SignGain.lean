import TraceGain

/- The diagonal blocks and the off-diagonal blocks have opposite
   parity under a change of sign in the second summand. -/
noncomputable section
open Matrix ShiftedGain AxesGain TaylorGain CrossGain CornerGain TraceGain
open scoped ComplexOrder MatrixOrder
namespace SignGain
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "Big" => Matrix (n ⊕ n) (n ⊕ n) ℂ

theorem commutes {X : Mat} (hx : X.PosDef) (M : Mat) (e : X*M = M*X) (f : ℝ → ℝ) :
    applyFn hx f * M = M * applyFn hx f := by
  have h := congrArg (axes (basis hx)) e
  rw [map_mul, map_mul, spectrum hx] at h
  suffices eq : axes (basis hx) (applyFn hx f * M) = axes (basis hx) (M * applyFn hx f) from
    (axes (basis hx)).injective eq
  rw [map_mul, map_mul, applyFn, StarAlgEquiv.apply_symm_apply]
  ext i j
  have k := congrArg (fun A : Mat => A i j) h
  dsimp only at k
  rw [diagonal_mul, mul_diagonal, mul_comm _ (hx.1.eigenvalues j : ℂ)] at k
  rw [diagonal_mul, mul_diagonal, mul_comm _ (f (hx.1.eigenvalues j) : ℂ)]
  by_cases z : axes (basis hx) M i j = 0
  · rw [z, mul_zero, mul_zero]
  rw [Complex.ofReal_injective (mul_right_cancel₀ z k)]

omit [Fintype n] in
def flipSign (n : Type) [Fintype n] [DecidableEq n] :
    unitary (Matrix (n ⊕ n) (n ⊕ n) ℂ) := by
  refine ⟨fromBlocks (1 : Matrix n n ℂ) 0 0 (-1 : Matrix n n ℂ), ?_⟩
  constructor <;> simp [Matrix.star_eq_conjTranspose, fromBlocks_conjTranspose,
    fromBlocks_multiply, fromBlocks_one]

def ends (B C : Mat) : Big := fromBlocks (0 : Mat) B C (0 : Mat)

theorem slope_zero {A D : Mat} (h : (both A D).PosDef) (B C : Mat) :
    pair (applyFn h slope) (ends B C) = 0 := by
  let U := flipSign n
  have e : both A D * (U : Big) = (U : Big) * both A D := by
    simp [U, flipSign, both, fromBlocks_multiply]
  have fixed : axes U (applyFn h slope) = applyFn h slope := by
    rw [axes, Unitary.conjStarAlgAut_symm_apply, Matrix.mul_assoc, commutes h _ e,
      ← Matrix.mul_assoc, U.property.1, Matrix.one_mul]
  have rev : axes U (ends B C) = -ends B C := by
    simp [axes, U, flipSign, ends,
      Matrix.star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply,
      fromBlocks_neg]
  have p := preserve U (applyFn h slope) (ends B C)
  rw [fixed, rev] at p
  simp only [pair, Matrix.mul_neg, trace_neg, Complex.neg_re] at p ⊢
  linarith

def G {X : Mat} (hx : X.PosDef) := (applyFn hx g).trace.re

lemma actual {A D : Mat} (B C : Mat) (h : (both A D).PosDef)
    (k : (both A D + ends B C).PosDef) : excess h k = G k - G h := by
  rw [excess, add_sub_cancel_left, slope_zero, sub_zero]
  rfl

theorem increasing {A D P Q : Mat} (B C : Mat)
    (h : (both A D).PosDef) (k : (both A D + ends B C).PosDef)
    (u : (both P Q).PosDef) (v : (both P Q + ends B C).PosDef)
    (le : both A D ≤ both P Q) : G k - G h ≤ G v - G u := by
  rw [← actual B C h k, ← actual B C u v]
  exact increases h k u v (by simp) le

theorem concavity {A D P Q : Mat} (B C : Mat)
    (h : (both A D).PosDef) (k : (both A D + ends B C).PosDef)
    (u : (both P Q).PosDef) (v : (both P Q + ends B C).PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (one : a+b=1) :
    a * (G k - G h) + b * (G v - G u) ≤
    G (MatrixLogGain.convex k v ha hb one) - G (MatrixLogGain.convex h u ha hb one) := by
  rw [← actual B C h k, ← actual B C u v]
  have r := concave h k u v (by simp) ha hb one
  have e : a • (both A D + ends B C) + b • (both P Q + ends B C) -
      (a • both A D + b • both P Q) = ends B C := by
    rw [smul_add, smul_add, add_add_add_comm, add_sub_cancel_left, ← add_smul, one, one_smul]
  have z : ∀ {X : Big}, X = a • both A D + b • both P Q → ∀ hx : X.PosDef,
      pair (applyFn hx slope) (ends B C) = 0 := by
    rintro X rfl
    have mix : a • both A D + b • both P Q = both (a • A + b • P) (a • D + b • Q) := by
      simp only [both, fromBlocks_smul, fromBlocks_add, smul_zero, add_zero]
    rw [mix]
    intro hx
    exact slope_zero hx B C
  unfold excess at r ⊢
  rw [e, z (X := a • both A D + b • both P Q) rfl, sub_zero] at r
  exact r

#print axioms commutes
#print axioms slope_zero
#print axioms increasing
#print axioms concavity
end SignGain
