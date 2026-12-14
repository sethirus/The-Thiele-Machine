import WireNoise
import WashClock
import TwoDials

/- Stop at minus log q. Keep the log reading at power zero, so that
   exponentiation there gives the geometric mean as well. -/
noncomputable section
open Matrix WireNoise WashClock WirePath Real SortedTrace Crossing
open scoped MatrixOrder ComplexOrder
namespace WireBounds
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

def value (X : Mat) (v : ℝ) := exp (score v (values X))

lemma geometric (X : Mat) :
    value X 0 = exp ((∑ i, log (values X i)) / Fintype.card n) := by
  simp [value, score]

lemma mean [Nonempty n] {X : Mat} (h : X.PosDef) {v : ℝ} (hv : v ≠ 0) :
    value X v = TwoDials.mean h.isHermitian.eigenvalues v := by
  have p : 0 < (∑ i, h.isHermitian.eigenvalues i ^ v) / (Fintype.card n : ℝ) :=
    div_pos (Finset.sum_pos (fun i _ => rpow_pos_of_pos (h.eigenvalues_pos i) _)
      Finset.univ_nonempty) (by positivity)
  rw [value, score, if_neg hv, TwoDials.mean, rpow_def_of_pos p]
  have e (i : n) : h.isHermitian.eigenvalues i ^ v =
      exp (v * log (h.isHermitian.eigenvalues i)) := by
    rw [rpow_def_of_pos (h.eigenvalues_pos i), mul_comm]
  simp only [moment, values, dif_pos h, e, div_eq_mul_inv, one_mul]

lemma endpoint {q : ℝ} (hq : 0 < q) (u : ℝ) :
    dial u (-log q) = 1 - (1-u)/q^2 := by
  rw [dial, mul_neg, exp_neg, two_mul, exp_add, exp_log hq]
  ring

theorem both (k : ℕ) {X : Table k} (h : X.PosDef) {q : ℝ} (a : 0 < q) (b : q ≤ 1)
    (u : ℝ) :
    (u < 1 → value X u ≤ value (noise k q X) (1-(1-u)/q^2)) ∧
    (1 < u → value (noise k q X) (1-(1-u)/q^2) ≤ value X u) := by
  have t : 0 ≤ -log q := neg_nonneg.mpr (log_nonpos a.le b)
  have e := WirePath.wires k t (WashClock.path (actual k) h _) u
  have z : trajectory (noise k) X 0 = X := by
    simp only [trajectory, max_self, neg_zero, exp_zero, WashProduct.init (actual k)]
  have y : trajectory (noise k) X (-log q) = noise k q X := by
    rw [trajectory, max_eq_left t, neg_neg, exp_log a]
  rw [z, y, endpoint a] at e
  exact ⟨fun l => exp_le_exp.mpr (e.1 l), fun l => exp_le_exp.mpr (e.2 l)⟩

theorem forward (k : ℕ) {X : Table k} (h : X.PosDef) {q : ℝ} (a : 0 < q) (b : q ≤ 1) :
    value (noise k q X) 2 ≤ value X (1+q^2) := by
  have e := (both k h a b (1+q^2)).2 (by nlinarith)
  rwa [show 1-(1-(1+q^2))/q^2 = 2 by field_simp; ring] at e

theorem reverse (k : ℕ) {X : Table k} (h : X.PosDef) {q u : ℝ} (a : 0 < q)
    (b : q ≤ 1) (l : u < 1) :
    value X u ≤ value (noise k q X) (1-(1-u)/q^2) :=
  (both k h a b u).1 l

end WireBounds
#print axioms WireBounds.geometric
#print axioms WireBounds.mean
#print axioms WireBounds.endpoint
#print axioms WireBounds.both
#print axioms WireBounds.forward
#print axioms WireBounds.reverse
