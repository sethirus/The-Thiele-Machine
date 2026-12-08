import Mathlib.MeasureTheory.Measure.MeasureSpace

open MeasureTheory Set

namespace DomeArea
/-- An area equality on Borel sets extends to the Lebesgue completion.
    Both enclosing sets are taken in the same invariant domain. -/
theorem completed_patch {X : Type*} [MeasurableSpace X] (μ : Measure X) (D : Set X) (hd : MeasurableSet D) (f : X → X)
    (borel : ∀ B ⊆ D, MeasurableSet B → μ (f '' B) = μ B)
    (A : Set X) (sub : A ⊆ D) (ha : NullMeasurableSet A μ) :
    μ (f '' A) = μ A := by
  obtain ⟨L,lsub,hl,leq⟩ := ha.exists_measurable_subset_ae_eq
  obtain ⟨U,usub,hu,ueq⟩ := ha.exists_measurable_superset_ae_eq
  have eqA : A ∩ D = A := inter_eq_left.mpr sub
  have upper : μ (U ∩ D) = μ A := by
    calc
      _ = μ (A ∩ D) := measure_congr (ueq.inter Filter.EventuallyEq.rfl)
      _ = μ A := congrArg μ eqA
  apply le_antisymm
  · calc
      _ ≤ μ (f '' (U ∩ D)) := measure_mono (image_mono (subset_inter usub sub))
      _ = μ (U ∩ D) := borel _ inter_subset_right (hu.inter hd)
      _ = μ A := upper
  · calc
      _ = μ L := (measure_congr leq).symm
      _ = μ (f '' L) := (borel _ (lsub.trans sub) hl).symm
      _ ≤ _ := measure_mono (image_mono lsub)


/-- The image of a completed measurable patch is again completed measurable.
    This remains true for infinite-area patches. Apply the area equality to
    the null remainder itself, so no subtraction of infinite areas occurs. -/
theorem completed_image {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (D : Set X) (f : X → X)
    (borel : ∀ B ⊆ D, MeasurableSet B → MeasurableSet (f '' B))
    (area : ∀ A ⊆ D, NullMeasurableSet A μ → μ (f '' A) = μ A)
    (A : Set X) (sub : A ⊆ D) (ha : NullMeasurableSet A μ) :
    NullMeasurableSet (f '' A) μ := by
  obtain ⟨L,lsub,hl,leq⟩ := ha.exists_measurable_subset_ae_eq
  have rem : μ (A \ L) = 0 := ae_le_set.mp leq.symm.le
  have img : μ (f '' (A \ L)) = 0 := by
    rw [area _ (diff_subset.trans sub) (ha.diff hl.nullMeasurableSet), rem]
  have cover : L ∪ (A \ L) = A := by
    ext x
    by_cases h : x ∈ L <;> simp [h]
    exact lsub h
  rw [← cover, Set.image_union]
  exact (borel L (lsub.trans sub) hl).nullMeasurableSet.union (.of_null img)

/-- Paste two area-preserving parts along a measurable invariant partition.
    The equality applies to Lebesgue-measurable subsets, even if the flow's
    global measurability has not been used as an assumption. -/
theorem join_patches {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (D E : Set X) (hD : MeasurableSet D) (sep : Disjoint D E) (f : X → X)
    (fd : MapsTo f D D) (fe : MapsTo f E E)
    (ad : ∀ A ⊆ D, NullMeasurableSet A μ → μ (f '' A) = μ A)
    (ae : ∀ A ⊆ E, NullMeasurableSet A μ → μ (f '' A) = μ A)
    (A : Set X) (sub : A ⊆ D ∪ E) (ha : NullMeasurableSet A μ) :
    μ (f '' A) = μ A := by
  have rest : A \ D ⊆ E := by
    intro x hx
    exact (sub hx.1).resolve_left hx.2
  have dmem (x) (hx : x ∈ A) : f x ∈ D ↔ x ∈ D := by
    constructor
    · intro hf
      by_contra hxD
      exact Set.disjoint_left.mp sep hf (fe (rest ⟨hx,hxD⟩))
    · exact fun h => fd h
  have first : (f '' A) ∩ D = f '' (A ∩ D) := by
    ext y
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hy⟩
      exact ⟨x,⟨hx,(dmem x hx).mp hy⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx.1,rfl⟩,fd hx.2⟩
  have last : (f '' A) \ D = f '' (A \ D) := by
    ext y
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hy⟩
      exact ⟨x,⟨hx,fun h => hy (fd h)⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx.1,rfl⟩,fun h => hx.2 ((dmem x hx.1).mp h)⟩
  calc
    _ = μ ((f '' A) ∩ D) + μ ((f '' A) \ D) := (measure_inter_add_diff _ hD).symm
    _ = μ (A ∩ D) + μ (A \ D) := by
      rw [first,last,ad _ inter_subset_right (ha.inter hD.nullMeasurableSet),
        ae _ rest (ha.diff hD.nullMeasurableSet)]
    _ = _ := measure_inter_add_diff _ hD

/-- Glue the four sign/energy faces. Membership may omit the exceptional
    set entirely. Branches are split a second time within each energy sign. -/
theorem four_patches {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (D : Bool → Bool → Set X) (f : X → X)
    (hm : ∀ i j, MeasurableSet (D i j))
    (across : Disjoint (D true true ∪ D true false) (D false true ∪ D false false))
    (within : ∀ i, Disjoint (D i true) (D i false))
    (stable : ∀ i j, MapsTo f (D i j) (D i j))
    (area : ∀ i j A, A ⊆ D i j → NullMeasurableSet A μ → μ (f '' A) = μ A)
    (A : Set X) (sub : A ⊆ (D true true ∪ D true false) ∪ (D false true ∪ D false false))
    (ha : NullMeasurableSet A μ) : μ (f '' A) = μ A := by
  have side (i) (B : Set X) (hs : B ⊆ D i true ∪ D i false) (hb : NullMeasurableSet B μ) :=
    join_patches μ _ _ (hm i true) (within i) f (stable i true) (stable i false)
      (area i true) (area i false) B hs hb
  exact join_patches μ _ _ ((hm true true).union (hm true false)) across f
    ((stable true true).union_union (stable true false))
    ((stable false true).union_union (stable false false)) (side true) (side false) A sub ha

end DomeArea

/-- info: 'DomeArea.completed_patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DomeArea.completed_patch
/-- info: 'DomeArea.join_patches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DomeArea.join_patches

/-- info: 'DomeArea.four_patches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DomeArea.four_patches

/-- info: 'DomeArea.completed_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DomeArea.completed_image
