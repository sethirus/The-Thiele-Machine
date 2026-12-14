import TwoCopies

/- Use one set of axes for both observables. The same weights must
   work for every pair of diagonal functions in those axes. -/
noncomputable section
open Matrix ShiftedGain AxesGain CornerAxes TwoCopies
namespace TraceWeights
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

def Reflect (W : Mat) := Wᴴ = W ∧ W * W = 1

theorem square {W : Mat} (hw : Reflect W) (X Y : Mat) :
    pair (X*W-W*X) (Y*W-W*Y) = 2 * pair X (Y - W*Y*Wᴴ) := by
  have right (Z : Mat) : pair (X*W) Z = pair X (Z*W) := by
    rw [pair, pair, conjTranspose_mul, hw.1, Matrix.mul_assoc,
      trace_mul_comm W, Matrix.mul_assoc]
  have left (Z : Mat) : pair (W*X) Z = pair X (W*Z) := by
    rw [pair, pair, conjTranspose_mul, hw.1, Matrix.mul_assoc]
  rw [leftSub, right, left, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc Y W W,
      ← Matrix.mul_assoc W W Y, hw.2, Matrix.one_mul, Matrix.mul_one, hw.1,
      Matrix.mul_assoc W Y W, rightSub, rightSub]
  ring

def diff (x : n → ℝ) (p : n × n) := x p.1 - x p.2

theorem entries (W : Mat) (x y : n → ℝ) :
    pair (diagR x * W - W * diagR x) (diagR y * W - W * diagR y) =
      ∑ p : n × n, AxesGain.weight W p * (diff x p * diff y p) := by
  rw [AxesGain.split]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [diagR, diagonal_mul, mul_diagonal, AxesGain.weight, diff,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

def Represents (U : unitary Mat) (L : Mat → Mat) :=
  ∃ w : n × n → ℝ, (∀ p, 0 ≤ w p) ∧ ∀ x y : n → ℝ,
    pair (copy U x) (L (copy U y)) =
      ∑ p : n × n, w p * (diff x p * diff y p)

theorem change (U : unitary Mat) {W : Mat} (h : Reflect W) :
    Represents U (fun Y => Y - W*Y*Wᴴ) := by
  refine ⟨fun p => AxesGain.weight (axes U W) p / 2,
    fun p => div_nonneg (Complex.normSq_nonneg _) (by norm_num), ?_⟩
  intro x y
  have eq := square h (copy U x) (copy U y)
  rw [← preserve U, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul,
      copy, copy, StarAlgEquiv.apply_symm_apply, StarAlgEquiv.apply_symm_apply, entries] at eq
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, eq, copy, copy]
  ring

end TraceWeights
#print axioms TraceWeights.square
#print axioms TraceWeights.entries
#print axioms TraceWeights.change
