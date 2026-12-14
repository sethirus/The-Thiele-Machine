import ScaleGain

/- Apply the trace inequalities to the two real diagonal entries of
   a square whose off-diagonal entries are both one. -/
noncomputable section
open Matrix ShiftedGain AxesGain TaylorGain CrossGain TraceGain SignGain SliceGain
open scoped ComplexOrder MatrixOrder Classical
namespace TileGain
local notation "Small" => Matrix Bool Bool ℂ
local notation "Pt" => ℝ × ℝ

def base (z : Pt) := tile z.1 z.2 0 0
def full (z : Pt) := tile z.1 z.2 1 1
def domain : Set (Pt) := {z | (base z).PosDef ∧ (full z).PosDef}
def J (z : Pt) : ℝ := if h : z ∈ domain then excess h.1 h.2 else 0

lemma at_matrices {z : Pt} {X Y : Small} (e : base z = X) (f : full z = Y)
    (u : X.PosDef) (v : Y.PosDef) : J z = excess u v := by
  subst X Y
  exact dif_pos (show z ∈ domain from ⟨u,v⟩)

lemma change (z : Pt) : full z - base z = tile 0 0 1 1 := by
  ext i j
  cases i <;> cases j <;> simp [base, full, tile]

lemma value {z : Pt} (u : (base z).PosDef) (v : (full z).PosDef) :
    J z = G v - G u := by
  let P := tile 1 0 0 0
  have e : base z * P = P * base z := by
    ext i j
    cases i <;> cases j <;> simp [P, base, tile, Matrix.mul_apply]
  have k := commutes u P e slope
  have l := congrArg (fun X : Small => X true false) k
  have r := congrArg (fun X : Small => X false true) k
  simp [P, tile, Matrix.mul_apply] at l r
  rw [at_matrices rfl rfl u v, excess]
  rw [change]
  simp [G, pair, trace, Matrix.diag, Matrix.mul_apply, tile, l, ← r]

lemma mix {a b : ℝ} (x y : Pt) (one : a+b=1) :
    base (a • x + b • y) = a • base x + b • base y ∧
    full (a • x + b • y) = a • full x + b • full y := by
  constructor <;> ext i j <;> cases i <;> cases j <;>
    simp [base, full, tile, Complex.real_smul, show (a : ℂ) + b = 1 by exact_mod_cast one]

theorem monotonicity : MonotoneOn J domain := by
  intro x hx y hy le
  have e : base y - base x = diagonal (fun i : Bool =>
      if i then ((y.2-x.2 : ℝ) : ℂ) else ((y.1-x.1 : ℝ) : ℂ)) := by
    ext i j
    cases i <;> cases j <;> simp [base, tile, diagonal]
  have h : base x ≤ base y := by
    rw [Matrix.le_iff, e, posSemidef_diagonal_iff]
    intro i
    cases i
    · exact Complex.zero_le_real.mpr (sub_nonneg.mpr le.1)
    · exact Complex.zero_le_real.mpr (sub_nonneg.mpr le.2)
  rw [at_matrices rfl rfl hx.1 hx.2, at_matrices rfl rfl hy.1 hy.2]
  exact increases hx.1 hx.2 hy.1 hy.2 ((change x).trans (change y).symm) h

theorem concavity : ConcaveOn ℝ domain J := by
  constructor
  · intro x hx y hy a b ha hb one
    obtain ⟨e,f⟩ := mix x y one
    constructor
    · rw [e]
      exact MatrixLogGain.convex hx.1 hy.1 ha hb one
    · rw [f]
      exact MatrixLogGain.convex hx.2 hy.2 ha hb one
  · intro x hx y hy a b ha hb one
    obtain ⟨e,f⟩ := mix x y one
    rw [at_matrices rfl rfl hx.1 hx.2, at_matrices rfl rfl hy.1 hy.2,
        at_matrices e f (MatrixLogGain.convex hx.1 hy.1 ha hb one)
          (MatrixLogGain.convex hx.2 hy.2 ha hb one)]
    exact TraceGain.concave hx.1 hx.2 hy.1 hy.2 ((change x).trans (change y).symm) ha hb one

end TileGain
#print axioms TileGain.value
#print axioms TileGain.monotonicity
#print axioms TileGain.concavity
