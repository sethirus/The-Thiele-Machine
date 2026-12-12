import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Group.Measure
import ThieleBook.MeasureParts
import ThieleBook.DomeGeometry
open MeasureTheory Set
noncomputable section
namespace DomeArea
private theorem branch_images {D : Set Plane} (hD : MeasurableSet D) (c g : Plane → Plane)
    (hc : Measurable c) (ci : InjOn c D)
    (shift : Plane) (stable : ∀ z ∈ D, shift + c z ∈ c '' D)
    (area : ∀ A ⊆ D, MeasurableSet A → volume (g '' A) = volume (c '' A))
    (A : Set Plane) (ha : MeasurableSet A) (sub : A ⊆ D) :
    let B := D ∩ c ⁻¹' ((fun z => shift + z) '' (c '' A))
    MeasurableSet B ∧ volume (g '' B) = volume (g '' A) := by
  let K := (fun z => shift + z) '' (c '' A)
  have kpre : K = (fun z => -shift + z) ⁻¹' (c '' A) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa [← add_assoc] using hx
    · intro hy
      exact ⟨-shift + y,hy,by simp [← add_assoc]⟩
  have measK : MeasurableSet K := by
    rw [kpre]
    exact (measurable_const.add measurable_id) (ha.image_of_measurable_injOn hc (ci.mono sub))
  have hB : MeasurableSet (D ∩ c ⁻¹' K) := hD.inter (hc measK)
  have imgB : c '' (D ∩ c ⁻¹' K) = K := by
    ext y
    constructor
    · rintro ⟨x,⟨_,hx⟩,rfl⟩; exact hx
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      rcases stable x (sub hx) with ⟨v,hv,ev⟩
      refine ⟨v,⟨hv,?_⟩,ev⟩
      change c v ∈ K
      rw [ev]
      exact ⟨c x,⟨x,hx,rfl⟩,rfl⟩
  refine ⟨hB,?_⟩
  change volume (g '' (D ∩ c ⁻¹' K)) = volume (g '' A)
  letI : (volume : Measure Plane).IsAddLeftInvariant :=
    (inferInstance : ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddLeftInvariant)
  rw [area _ inter_subset_left hB, imgB, area _ sub ha, kpre, measure_preimage_add]

theorem swap_area (B : Set Plane) : volume (Prod.swap '' B) = volume B := by
  have eq : Prod.swap '' B = Prod.swap ⁻¹' B := by
    ext ⟨a,b⟩
    constructor
    · rintro ⟨⟨x,y⟩,hx,h⟩
      cases h
      exact hx
    · exact fun h => ⟨(b,a),h,rfl⟩
  rw [eq]
  exact Measure.measurePreserving_swap.measure_preimage_emb
    MeasurableEquiv.prodComm.measurableEmbedding B



/-- Only the scalar trajectory identity enters here. In particular, measurability
    of the time map or preservation of planar area is never a premise. -/
private theorem flow_borel (D : Set Plane) (hd : MeasurableSet D) (c g f : Plane → Plane)
    (hc : Measurable c) (ci : InjOn c D) (hg : Measurable g) (gi : InjOn g D)
    (v : Plane) (motion : ∀ z ∈ D, ∃ y ∈ D, c y = v+c z ∧ f (g z) = g y)
    (area : ∀ A ⊆ D, MeasurableSet A → volume (g '' A) = volume (c '' A))
    (Q : Set Plane) (qsub : Q ⊆ g '' D) (hQ : MeasurableSet Q) :
    MeasurableSet (f '' Q) ∧ volume (f '' Q) = volume Q := by
  let A := D ∩ g ⁻¹' Q
  have ia : g '' A = Q := by
    ext p
    constructor
    · rintro ⟨z,⟨_,hz⟩,rfl⟩; exact hz
    · intro h
      obtain ⟨z,hz,rfl⟩ := qsub h
      exact ⟨z,⟨hz,h⟩,rfl⟩
  have stable (z) (hz : z ∈ D) : v + c z ∈ c '' D := by
    obtain ⟨y,hy,eq,_⟩ := motion z hz
    exact ⟨y,hy,eq⟩
  let B := D ∩ c ⁻¹' ((fun z => v+z) '' (c '' A))
  have ib : f '' Q = g '' B := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨z,hz,rfl⟩ := qsub hx
      obtain ⟨y,hy,ec,ef⟩ := motion z hz
      exact ⟨y,⟨hy,⟨c z,⟨z,⟨hz,hx⟩,rfl⟩,ec.symm⟩⟩,ef.symm⟩
    · rintro ⟨y,⟨hy,_,⟨z,⟨hz,hq⟩,rfl⟩,eq⟩,rfl⟩
      obtain ⟨k,hk,ec,ef⟩ := motion z hz
      have ky : k=y := ci hk hy (ec.trans eq)
      exact ⟨g z,hq,ky ▸ ef⟩
  have eq := branch_images hd c g hc ci v stable area A (hd.inter (hg hQ)) inter_subset_left
  constructor
  · rw [ib]
    exact eq.1.image_of_measurable_injOn hg (gi.mono inter_subset_left)
  · rw [ib, ← ia]
    exact eq.2

theorem flow_patch (D : Set Plane) (hd : MeasurableSet D) (c g f : Plane → Plane)
    (hc : Measurable c) (ci : InjOn c D) (hg : Measurable g) (gi : InjOn g D)
    (v : Plane) (motion : ∀ z ∈ D, ∃ y ∈ D, c y = v+c z ∧ f (g z) = g y)
    (area : ∀ A ⊆ D, MeasurableSet A → volume (g '' A) = volume (c '' A))
    (P : Set Plane) (sub : P ⊆ g '' D) (hp : NullMeasurableSet P volume) :
    volume (f '' P) = volume P :=
  completed_patch volume _ (hd.image_of_measurable_injOn hg gi) f
    (fun Q hQ mQ => (flow_borel D hd c g f hc ci hg gi v motion area Q hQ mQ).2) P sub hp

theorem flow_image_measurable (D : Set Plane) (hd : MeasurableSet D) (c g f : Plane → Plane)
    (hc : Measurable c) (ci : InjOn c D) (hg : Measurable g) (gi : InjOn g D)
    (v : Plane) (motion : ∀ z ∈ D, ∃ y ∈ D, c y = v+c z ∧ f (g z) = g y)
    (area : ∀ A ⊆ D, MeasurableSet A → volume (g '' A) = volume (c '' A))
    (P : Set Plane) (sub : P ⊆ g '' D) (hp : NullMeasurableSet P volume) :
    NullMeasurableSet (f '' P) volume :=
  completed_image volume _ f
    (fun Q hQ mQ => (flow_borel D hd c g f hc ci hg gi v motion area Q hQ mQ).1)
    (flow_patch D hd c g f hc ci hg gi v motion area) P sub hp

end DomeArea
/-- info: 'DomeArea.flow_patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DomeArea.flow_patch

/-- info: 'DomeArea.flow_image_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DomeArea.flow_image_measurable
