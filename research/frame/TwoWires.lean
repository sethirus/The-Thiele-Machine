import TwoBudgets
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/- The safe is the first index. The memory indices 0,1,2,3 mean
   ++,+-,-+,--. All coefficients are real in this basis. -/
noncomputable section
open Real
namespace TwoWires
abbrev Label := Bool × Fin 4

def code (i : Bool) (j : Fin 4) : ℝ :=
  if i then ![0,1/√2,1/√2,0] j else ![1,0,0,0] j

def amplitude (x : Label) := code x.1 x.2 / √2
def state (x y : Label) := amplitude x * amplitude y
def swapSafe (A : Label → Label → ℝ) : Matrix Label Label ℝ :=
  Matrix.of fun x y => A (y.1,x.2) (x.1,y.2)
def flip (x : Label) : Label := (x.1, ![1,0,3,2] x.2)
def X := swapSafe state
def Y : Matrix Label Label ℝ := Matrix.of fun x y => X (flip x) (flip y)

theorem codewords (i j : Bool) :
    ∑ k, code i k * code j k = if i = j then 1 else 0 := by
  cases i <;> cases j <;> norm_num [Fin.sum_univ_succ,code]
  all_goals field_simp
  all_goals norm_num

theorem norm : ∑ x, amplitude x ^ 2 = 1 := by
  rw [Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_succ,amplitude,code,div_pow]

theorem involution (x : Label) : flip (flip x) = x := by
  obtain ⟨i,j⟩ := x
  fin_cases j <;> rfl

theorem forward : (X * Y) (false,0) (true,1) = 1/(4*√2) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  norm_num [X,Y,swapSafe,state,flip,amplitude,code,Fin.sum_univ_succ]
  field_simp
  norm_num [show (√2:ℝ)^(2*2) = 4 by rw [pow_mul];norm_num]

theorem reverse : (Y * X) (false,0) (true,1) = 1/(8*√2) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  norm_num [X,Y,swapSafe,state,flip,amplitude,code,Fin.sum_univ_succ]
  field_simp
  change (1+(0:ℝ))*8 = (√2:ℝ)^(2*3)
  rw [pow_mul]
  norm_num

theorem distinct : ¬Commute X Y := by
  intro h
  have e := congrArg (fun A : Matrix Label Label ℝ => A (false,0) (true,1)) h.eq
  change (X*Y) (false,0) (true,1) = (Y*X) (false,0) (true,1) at e
  rw [forward,reverse] at e
  field_simp at e
  linarith
#print axioms codewords
#print axioms norm
#print axioms involution
#print axioms forward
#print axioms reverse
#print axioms distinct
end TwoWires
