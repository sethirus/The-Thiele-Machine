import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp

open Filter MeasureTheory
namespace Outcome

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- On nonzero vectors this is equality of rays, ignoring normalization and phase. -/
def Ray (μ : Measure X) (u v : X → ℂ) : Prop :=
  ∃ z : ℂ, z ≠ 0 ∧ ∀ᵐ x ∂μ, u x = z * v x

theorem cancel {w u v : X → ℂ} (hw : ∀ᵐ x ∂μ, w x ≠ 0) :
    Ray μ (w * u) (w * v) → Ray μ u v := by
  rintro ⟨z,hz,h⟩
  refine ⟨z,hz,?_⟩
  filter_upwards [hw,h] with x hx he
  exact mul_left_cancel₀ hx (by
    rw [mul_left_comm (w x)]
    exact he)

theorem gaussian (g : X → ℝ) (u v : X → ℂ) :
    Ray μ ((fun x => (Real.exp (g x) : ℂ)) * u)
      ((fun x => (Real.exp (g x) : ℂ)) * v) → Ray μ u v := by
  apply cancel
  exact Eventually.of_forall fun x => Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

/-- Test cross-label collisions only on a class containing the two swapped inputs.
    In L² take bounded masks and one square-integrable envelope nonzero a.e. -/
theorem hidden {w b r : X → ℂ} (hw : ∀ᵐ x ∂μ, w x ≠ 0)
    (hr : ∀ᵐ x ∂μ, r x ≠ 0) (D : Set (X → ℂ))
    (left : b * r ∈ D) (right : w * r ∈ D) :
    (∀ u ∈ D, ∀ v ∈ D, Ray μ (w * u) (b * v) → Ray μ u v) ↔ Ray μ b w := by
  constructor
  · intro h
    apply cancel hr
    rw [mul_comm r, mul_comm r]
    apply h _ left _ right
    refine ⟨1,one_ne_zero,Eventually.of_forall fun x => ?_⟩
    rw [one_mul, mul_left_comm w]
  · rintro ⟨z,hz,h⟩ u _ v _ ⟨a,ha,e⟩
    apply cancel hw
    refine ⟨a*z,mul_ne_zero ha hz,?_⟩
    filter_upwards [h,e] with x hx eq
    simp only [Pi.mul_apply] at eq ⊢
    rw [eq,hx]
    ac_rfl

def plus : Bool → ℂ := fun _ => 1
def minus : Bool → ℂ := fun x => if x then -1 else 1
def keep : Bool → ℂ := fun x => if x then 0 else 1

theorem projection :
    (¬ ∃ z : ℂ, ∀ x, plus x = z * minus x) ∧
    keep * plus = keep * minus ∧ (keep * plus) false = 1 := by
  refine ⟨?_,?_,by simp [keep,plus]⟩
  · rintro ⟨z,h⟩
    have f := h false
    have t := h true
    simp [plus, minus] at f t
    rw [← f] at t
    norm_num at t
  · funext x
    cases x <;> simp [keep,plus,minus]

end Outcome

#print axioms Outcome.cancel
#print axioms Outcome.gaussian
#print axioms Outcome.hidden
#print axioms Outcome.projection
