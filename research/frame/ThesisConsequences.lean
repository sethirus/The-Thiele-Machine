import Cooling
import Spread
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Set.Card

/-! The deductions in the remark "What follows from it"
(`spec:thesis-consequences`) that rest on results proved in Lean: the
dimension of a tensor product, the count of outside finishes, and the
sentences on the test for thermalizing laws. The sentences that rest on
`spec:noisy`, `spec:quantum` and `spec:thermal-floor` are in
`ThesisConsequences.v`.

The thesis enters as a hypothesis only: a step that fixes the identity. -/

open Filter Topology TensorProduct
namespace ThesisConsequences

section Product
variable (K M O : Type*) [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup O] [Module K O]

/-- Two finite factors give a finite product, for a tensor product. -/
theorem tensor_finite [FiniteDimensional K M] [FiniteDimensional K O] :
    FiniteDimensional K (M ⊗[K] O) ∧
    Module.finrank K (M ⊗[K] O) = Module.finrank K M * Module.finrank K O :=
  ⟨inferInstance, Module.finrank_tensorProduct⟩

/-- With a finite carrier, a whole of infinite dimension has an outside of
    infinite dimension. -/
theorem outside_infinite_dimensional [FiniteDimensional K M]
    (whole : ¬ FiniteDimensional K (M ⊗[K] O)) : ¬ FiniteDimensional K O :=
  fun h => whole (haveI := h; (tensor_finite K M O).1)
end Product

/-- `spec:outside-room` under its own hypotheses: a one-to-one whole step
    and a fixed inside finish. The outside finish is one-to-one on the
    joint starts, so it takes as many values as there are starts. -/
theorem outside_finishes {M O : Type*} (G : M × O → M × O)
    (inj : Function.Injective G) (J : Set (M × O)) (m : M)
    (same : ∀ x ∈ J, (G x).1 = m) :
    Set.InjOn (fun x => (G x).2) J ∧
    ((fun x => (G x).2) '' J).ncard = J.ncard :=
  have h := Spread.outside G inj J m same
  ⟨h, h.ncard_image⟩

section Test
variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- In dimension d the even mixture is the identity over d. A linear step
    fixes one exactly when it fixes the other. -/
theorem even_mixture_test (F : R →ₗ[ℝ] R) (d : ℕ) (hd : d ≠ 0) :
    F ((d : ℝ)⁻¹ • (1 : R)) = (d : ℝ)⁻¹ • (1 : R) ↔ F 1 = 1 := by
  have c : ((d : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hd)
  rw [map_smul]
  exact ⟨fun h => smul_right_injective R c h, fun h => by rw [h]⟩

/-- The same for an equation of motion: the even mixture has zero rate
    exactly when the identity has. -/
theorem even_mixture_rate (G : R →ₗ[ℝ] R) (d : ℕ) (hd : d ≠ 0) :
    G ((d : ℝ)⁻¹ • (1 : R)) = 0 ↔ G 1 = 0 := by
  have c : ((d : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hd)
  rw [map_smul, smul_eq_zero]
  exact ⟨fun h => h.resolve_left c, Or.inr⟩
end Test

/-- Convergence from the even mixture to a different state suffices: the
    step then moves the identity, which the thesis forbids. -/
theorem convergence_suffices {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    (F : E →ₗ[ℝ] E) (d : ℕ) (hd : d ≠ 0) (v : E)
    (h : Tendsto (fun n : ℕ => (⇑F)^[n] ((d : ℝ)⁻¹ • (1 : E))) atTop (𝓝 v))
    (different : v ≠ (d : ℝ)⁻¹ • (1 : E)) : F 1 ≠ 1 :=
  fun fixed => Cooling.limit _ v F h different ((even_mixture_test F d hd).mpr fixed)

/-- A step that fixes the even mixture passes: from there it converges to
    nothing else. -/
theorem fixing_passes {X : Type*} [MetricSpace X] (u v : X) (f : X → X)
    (fixed : f u = u) (h : Tendsto (fun n : ℕ => f^[n] u) atTop (𝓝 v)) :
    v = u := by
  by_contra different
  exact Cooling.limit u v f h different fixed

/-- An equation whose jumps are normal fixes the identity, so it passes. -/
theorem normal_jumps_pass {R I : Type*} [Ring R] [Algebra ℝ R] (h : R)
    (s : Finset I) (a b : I → R) (hn : ∀ i ∈ s, a i * b i = b i * a i) :
    h * 1 - 1 * h + ∑ i ∈ s, Cooling.jump (a i) (b i) 1 = 0 :=
  Cooling.normal h s a b hn

section Temperature
variable {S : Type*} [Fintype S]

/-- The thermal spread for energies E at temperature T. -/
noncomputable def gibbs (E : S → ℝ) (T : ℝ) (i : S) : ℝ :=
  Real.exp (-E i / T) / ∑ j, Real.exp (-E j / T)

/-- With equal energies the thermal spread is even at every temperature. -/
theorem equal_energies [Nonempty S] (e T : ℝ) :
    gibbs (fun _ : S => e) T = fun _ => (Fintype.card S : ℝ)⁻¹ := by
  funext i
  have pos : Real.exp (-e / T) ≠ 0 := (Real.exp_pos _).ne'
  have card : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [gibbs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- A preferred temperature alone does not decide the test. This step sends
    every spread to the thermal spread at temperature T in one move, and
    with equal energies it fixes the even spread. -/
theorem preferred_temperature_alone [Nonempty S] (e T : ℝ) :
    let g : S → ℝ := gibbs (fun _ : S => e) T
    let u : S → ℝ := fun _ => (Fintype.card S : ℝ)⁻¹
    let f : (S → ℝ) → (S → ℝ) := fun p => (∑ i, p i) • g
    (∀ p : S → ℝ, ∑ i, p i = 1 → Tendsto (fun n : ℕ => f^[n] p) atTop (𝓝 g)) ∧
    f u = u := by
  intro g u f
  have same : g = u := equal_energies e T
  have total : ∑ i, u i = 1 := by
    have card : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have fixed : f u = u := by simp only [f, total, one_smul, same]
  refine ⟨fun p hp => ?_, fixed⟩
  have step : ∀ n : ℕ, f^[n+1] p = g := by
    intro n
    induction n with
    | zero => simp only [zero_add, Function.iterate_one, f, hp, one_smul]
    | succ n ih => rw [Function.iterate_succ_apply', ih, same, fixed]
  exact tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm]
    exact step k

/-- Two levels with upward rate a and downward rate b. With a below b the
    even population moves (`Cooling.imbalance`). With equal rates, which is
    the case of equal energies, it stays. -/
theorem two_level_rates (a b : ℝ) (ha : 0 ≤ a) :
    (a < b → a * (1 - 1/2) - b * (1/2) < 0) ∧
    (a = b → a * (1 - 1/2) - b * (1/2) = 0) :=
  ⟨fun hb => (Cooling.imbalance a b ha hb).1, fun h => by rw [h]; ring⟩
end Temperature

end ThesisConsequences
#print axioms ThesisConsequences.tensor_finite
#print axioms ThesisConsequences.outside_infinite_dimensional
#print axioms ThesisConsequences.outside_finishes
#print axioms ThesisConsequences.even_mixture_test
#print axioms ThesisConsequences.even_mixture_rate
#print axioms ThesisConsequences.convergence_suffices
#print axioms ThesisConsequences.fixing_passes
#print axioms ThesisConsequences.normal_jumps_pass
#print axioms ThesisConsequences.equal_energies
#print axioms ThesisConsequences.preferred_temperature_alone
#print axioms ThesisConsequences.two_level_rates
