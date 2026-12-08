import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set
open scoped ENNReal
namespace DomeArea
/-- The scalar substitution on each vertical section gives ordinary product
    measure as a weighted integral over the horizontal (energy) sections. -/
theorem energy_slices {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (A B : Set (X × Y)) (a : MeasurableSet A) (b : MeasurableSet B)
    (w : X × Y → ℝ≥0∞) (hw : Measurable w)
    (section_area : ∀ x, ν (Prod.mk x ⁻¹' B) =
      ∫⁻ y in Prod.mk x ⁻¹' A, w (x,y) ∂ν) :
    (μ.prod ν) B = ∫⁻ y, ∫⁻ x in (fun x => (x,y)) ⁻¹' A, w (x,y) ∂μ ∂ν := by
  classical
  let f := A.indicator w
  have hf : Measurable f := hw.indicator a
  rw [Measure.prod_apply b]
  calc
    _ = ∫⁻ x, ∫⁻ y, f (x,y) ∂ν ∂μ := by
      apply lintegral_congr
      intro x
      rw [section_area, ← lintegral_indicator (measurable_prodMk_left a)]
      apply lintegral_congr
      intro y
      by_cases h : (x,y) ∈ A <;> simp [f,h]
    _ = ∫⁻ z, f z ∂(μ.prod ν) := (lintegral_prod f hf.aemeasurable).symm
    _ = ∫⁻ y, ∫⁻ x, f (x,y) ∂μ ∂ν := lintegral_prod_symm f hf.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro y
      rw [← lintegral_indicator (measurable_prodMk_right a)]
      apply lintegral_congr
      intro x
      by_cases h : (x,y) ∈ A <;> simp [f,h]
end DomeArea
/-- info: 'DomeArea.energy_slices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DomeArea.energy_slices
