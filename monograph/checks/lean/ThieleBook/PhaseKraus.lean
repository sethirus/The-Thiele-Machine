import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
open scoped BigOperators Matrix
noncomputable section
namespace PhaseKraus
variable {A : Type*} [Fintype A] [DecidableEq A]

def amplitude (p : Set.Icc (0:ℝ) 1) (s b : Bool) : ℝ :=
  if s then (if b then -1 else 1) * Real.sqrt p else Real.sqrt (1-(p:ℝ))

def kraus (p : Set.Icc (0:ℝ) 1) (b : A → Bool) (s : Bool) : Matrix A A ℂ :=
  Matrix.diagonal fun i => ((amplitude p s (b i) : ℝ) : ℂ)

theorem pair_weights (p : Set.Icc (0:ℝ) 1) (i j : Bool) :
    ∑ s : Bool, amplitude p s i * amplitude p s j =
      if i=j then 1 else 1-2*(p:ℝ) := by
  have hp := Real.sq_sqrt p.2.1
  have hq := Real.sq_sqrt (sub_nonneg.mpr p.2.2)
  cases i <;> cases j <;> simp [amplitude] <;> nlinarith

/-- The two Kraus operators define a trace-preserving channel. -/
theorem complete (p : Set.Icc (0:ℝ) 1) (b : A → Bool) :
    ∑ s : Bool, (kraus p b s).conjTranspose * kraus p b s = 1 := by
  ext i j
  simp only [Matrix.sum_apply, kraus, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  by_cases h : i=j
  · subst j
    simpa [Matrix.diagonal_apply, Complex.ofReal_mul, Complex.ofReal_sum] using
      congrArg Complex.ofReal (pair_weights p (b i) (b i))
  · simp [h]

/-- A noise tick damps exactly the entries whose two bit values disagree. -/
theorem entries (p : Set.Icc (0:ℝ) 1) (b : A → Bool) (R : Matrix A A ℂ) (i j : A) :
    (∑ s : Bool, kraus p b s * R * (kraus p b s).conjTranspose) i j =
      (if b i=b j then 1 else ((1-2*(p:ℝ):ℝ):ℂ)) * R i j := by
  simp only [Matrix.sum_apply, kraus, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  calc
    _ = (∑ s : Bool, (amplitude p s (b i) : ℂ) * amplitude p s (b j)) * R i j := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      simp
      ring
    _ = _ := by
      congr 1
      have h := congrArg Complex.ofReal (pair_weights p (b i) (b j))
      by_cases eq : b i=b j <;> simpa [eq, Complex.ofReal_sum] using h


end PhaseKraus
/-- info: 'PhaseKraus.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PhaseKraus.complete
/-- info: 'PhaseKraus.entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PhaseKraus.entries
