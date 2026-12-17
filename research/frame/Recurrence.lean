import Mathlib.Dynamics.Ergodic.Conservative

open MeasureTheory Filter Topology

namespace Recurrence

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
  [SecondCountableTopology α] [OpensMeasurableSpace α]
  {μ : Measure α} [IsFiniteMeasure μ] {f : α → α}

/-- Finite measure gives returns to neighborhoods for almost every
    start. No exact return time is asserted on a continuous space. -/
theorem visits (hf : MeasurePreserving f μ μ) :
    ∀ᵐ x ∂μ, ∀ s ∈ 𝓝 x, ∃ᶠ n in atTop, f^[n] x ∈ s :=
  hf.conservative.ae_frequently_mem_of_mem_nhds

/-- A permanent positive gap contradicts even approximate return.
    The exceptional null set is independent of the continuous reading. -/
theorem noGap (hf : MeasurePreserving f μ μ) :
    ∀ᵐ x ∂μ, ∀ r : α → ℝ, ContinuousAt r x →
      ∀ y : ℝ, r x < y → ¬ (∀ᶠ n in atTop, y ≤ r (f^[n] x)) := by
  filter_upwards [visits hf] with x hx
  intro r hr y hy h
  have hfreq := hx (r ⁻¹' Set.Iio y) (hr.preimage_mem_nhds (Iio_mem_nhds hy))
  exact hfreq (h.mono (fun _ hn => not_lt_of_ge hn))

theorem constantOnRuns (hf : MeasurePreserving f μ μ) (r : α → ℝ)
    (hr : Continuous r) (hinc : ∀ x, r x ≤ r (f x)) :
    ∀ᵐ x ∂μ, ∀ k : ℕ, r (f^[k] x) = r x := by
  filter_upwards [noGap hf] with x hx
  have mono : Monotone (fun n : ℕ => r (f^[n] x)) := by
    apply monotone_nat_of_le_succ
    intro n
    simp only [Function.iterate_succ_apply']
    exact hinc _
  intro k
  refine le_antisymm (le_of_not_gt fun h => ?_) (mono (Nat.zero_le k))
  exact hx r hr.continuousAt _ h ((eventually_ge_atTop k).mono (fun _ hn => mono hn))

#print axioms visits
#print axioms noGap
#print axioms constantOnRuns

end Recurrence

namespace StableReading

variable {X : Type*} {R : X → X → Prop} {q : X → Prop}

def stable (R : X → X → Prop) (q : X → Prop) :=
  ∀ x y, q x → R x y → q y

def kept (R : X → X → Prop) (q : X → Prop) (x : X) :=
  ∀ y, R x y → (q y ↔ q x)

def yes (R : X → X → Prop) (q : X → Prop) (x : X) :=
  ∀ y, R x y → q y

theorem stableCore (tr : Transitive R) : stable R (yes R q) :=
  fun _ _ hx hxy _ hyz => hx _ (tr hxy hyz)

theorem greatest (re : Reflexive R) :
    (∀ x, yes R q x → q x) ∧
    ∀ p, stable R p → (∀ x, p x → q x) → (∀ x, p x → yes R q x) :=
  ⟨fun x h => h x (re x), fun _ hp incl x hx y r => incl y (hp x y hx r)⟩

theorem eitherAnswer (re : Reflexive R) (x : X) :
    kept R q x ↔ yes R q x ∨ yes R (fun z => ¬ q z) x := by
  constructor
  · intro h
    by_cases a : q x
    · exact Or.inl (fun y r => (h y r).mpr a)
    · exact Or.inr (fun y r b => a ((h y r).mp b))
  · rintro (h|h) y r
    · exact ⟨fun _ => h x (re x), fun _ => h y r⟩
    · exact ⟨fun a => (h y r a).elim, fun a => (h x (re x) a).elim⟩

theorem ever (x : X) :
    yes R (fun z => ¬ q z) x ↔ ¬ ∃ y, R x y ∧ q y := by
  constructor
  · rintro h ⟨y,r,a⟩
    exact h y r a
  · exact fun h y r a => h ⟨y,r,a⟩

#print axioms stableCore
#print axioms greatest
#print axioms eitherAnswer
#print axioms ever

end StableReading
