import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/- Finite positive sums of the inverse terms and their pointwise limits.
   V is the real space of blocks and U is the real space of test vectors
   (use the real part of the complex inner product). -/
noncomputable section
open Filter Topology Finset
namespace InverseGain
variable {V U : Type} [AddCommGroup V] [Module ℝ V] [PartialOrder V]
    [AddCommGroup U] {D : Set V}

/-- Q is the shifted quadratic form. The last identity is the expansion at
    the solution of the linear system, on the real underlying space. -/
structure Form (D : Set V) (U : Type) [AddCommGroup U] where
  Q : V → U → ℝ
  pairing : U → ℝ
  solve : V → U
  pos : ∀ x ∈ D, ∀ z, 0 ≤ Q x z
  inc : ∀ x ∈ D, ∀ y ∈ D, x ≤ y → ∀ z, Q x z ≤ Q y z
  blend : ∀ x ∈ D, ∀ y ∈ D, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 → ∀ z,
    Q (a • x + b • y) z = a * Q x z + b * Q y z
  expand : ∀ x ∈ D, ∀ z, Q x (z - solve x) =
    Q x z - 2*pairing z + pairing (solve x)
  zero : ∀ x ∈ D, Q x 0 = 0

def part (F : Form D U) (x : V) := -F.pairing (F.solve x)

theorem trial (F : Form D U) {x : V} (hx : x ∈ D) (z : U) :
    part F x ≤ F.Q x z - 2*F.pairing z := by
  have h := F.pos x hx (z - F.solve x)
  rw [F.expand x hx] at h
  unfold part; linarith

theorem optimum (F : Form D U) {x : V} (hx : x ∈ D) :
    part F x = F.Q x (F.solve x) - 2*F.pairing (F.solve x) := by
  have h := F.expand x hx (F.solve x)
  rw [sub_self, F.zero x hx] at h
  unfold part; linarith

theorem order (F : Form D U) : MonotoneOn (part F) D := by
  intro x hx y hy le
  rw [optimum F hy]
  exact (trial F hx _).trans (sub_le_sub_right (F.inc x hx y hy le _) _)

theorem bend (hD : Convex ℝ D) (F : Form D U) : ConcaveOn ℝ D (part F) := by
  refine ⟨hD, ?_⟩
  intro x hx y hy a b ha hb one
  have hm := hD hx hy ha hb one
  let z := F.solve (a • x + b • y)
  rw [optimum F hm, F.blend x hx y hy a b ha hb one]
  simp only [smul_eq_mul]
  change _ ≤ a * F.Q x z + b * F.Q y z - 2*F.pairing z
  nlinarith only [mul_le_mul_of_nonneg_left (trial F hx z) ha,
    mul_le_mul_of_nonneg_left (trial F hy z) hb,
    congrArg (fun r : ℝ => r * F.pairing z) one]

/-- A cutoff and quadrature may use different numbers of terms. -/
theorem limit (hD : Convex ℝ D) (m : ℕ → ℕ)
    (forms : ∀ n, Fin (m n) → Form D U) (w : ∀ n, Fin (m n) → ℝ)
    (hw : ∀ n i, 0 ≤ w n i) (c : ℕ → ℝ) (J : V → ℝ)
    (tends : ∀ x ∈ D, Tendsto
      (fun n => c n + ∑ i, w n i * part (forms n i) x) atTop (𝓝 (J x))) :
    MonotoneOn J D ∧ ConcaveOn ℝ D J := by
  constructor
  · intro x hx y hy le
    apply le_of_tendsto_of_tendsto (tends x hx) (tends y hy)
    exact Eventually.of_forall fun n => add_le_add (le_refl _) (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (order (forms n i) hx hy le) (hw n i))
  refine ⟨hD, ?_⟩
  intro x hx y hy a b ha hb one
  simp only [smul_eq_mul]
  apply le_of_tendsto_of_tendsto (((tends x hx).const_mul a).add ((tends y hy).const_mul b))
    (tends _ (hD hx hy ha hb one))
  refine Eventually.of_forall fun n => ?_
  simp only [mul_add, Finset.mul_sum]
  rw [add_add_add_comm, ← add_mul, one, one_mul, ← Finset.sum_add_distrib]
  refine add_le_add (le_refl _) (sum_le_sum fun i _ => ?_)
  have e := (bend hD (forms n i)).2 hx hy ha hb one
  simp only [smul_eq_mul] at e
  convert mul_le_mul_of_nonneg_left e (hw n i) using 1
  ring

#print axioms trial
#print axioms optimum
#print axioms order
#print axioms bend
#print axioms limit
end InverseGain
