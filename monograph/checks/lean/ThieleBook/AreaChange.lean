import ThieleBook.DomeGeometry
import ThieleBook.EnergySlices
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Prod
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace DomeArea
def slice (A : Set Plane) (E : ℝ) := (fun x : ℝ => (x,E)) ⁻¹' A

/-- Ordinary planar Lebesgue area, disintegrated by the energy coordinate.
    The absolute derivative belongs to the inverse energy map at fixed x. -/
theorem by_energy (g dg : ℝ → ℝ → ℝ) (A : Set Plane) (hA : MeasurableSet A)
    (hg : Measurable (chart g)) (hinj : InjOn (chart g) A)
    (hd : ∀ x E, (x,E) ∈ A → HasDerivAt (g x) (dg x E) E)
    (hm : Measurable (fun z : Plane => ENNReal.ofReal |dg z.1 z.2|)) :
    volume (chart g '' A) =
      ∫⁻ E, ∫⁻ x in slice A E, ENNReal.ofReal |dg x E| := by
  have him := hA.image_of_measurable_injOn hg hinj
  change (volume.prod volume) (chart g '' A) = _
  apply energy_slices volume volume A (chart g '' A) hA him _ hm
  intro x
  let U := Prod.mk x ⁻¹' A
  have hU : MeasurableSet U := measurable_prodMk_left hA
  have image_eq : Prod.mk x ⁻¹' (chart g '' A) = g x '' U := by
    ext y
    constructor
    · rintro ⟨⟨z,e⟩, hz, he⟩
      obtain rfl : z = x := congrArg Prod.fst he
      exact ⟨e,hz,congrArg Prod.snd he⟩
    · rintro ⟨e,he,rfl⟩
      exact ⟨(x,e),he,rfl⟩
  have gi : InjOn (g x) U := by
    intro a ha b hb h
    exact congrArg Prod.snd (hinj ha hb (Prod.ext rfl h))
  have eq := lintegral_image_eq_lintegral_abs_deriv_mul hU
    (fun E hE => (hd x E hE).hasDerivWithinAt) gi (fun _ => (1:ℝ≥0∞))
  rw [image_eq]
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul, mul_one] at eq
  exact eq


end DomeArea
/-- info: 'DomeArea.by_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DomeArea.by_energy
