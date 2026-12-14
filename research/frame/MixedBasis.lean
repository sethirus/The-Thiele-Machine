import MixedPort
import Mathlib.Analysis.Matrix.Order

/- A backwards preparation in the preparation basis on F and the
   pulled-back test's eigenbasis on R. The columns of U give this
   product basis in the original test's eigenbasis. -/
noncomputable section
open Finset Matrix Real MixedPort
namespace MixedBasis
variable {F R : Type} [Fintype F] [Fintype R]
    [DecidableEq F] [DecidableEq R]

abbrev Basis (F R : Type) := Matrix (F × R) (F × R) ℂ

def z (U : Basis F R) (i : F) (j : R) (k : F × R) := ‖U k (i,j)‖^2

def avg (U : Basis F R) (w : F → ℝ) (x : F × R → ℝ) (j : R) :=
  ∑ i, w i * ((Uᴴ * diagonal (fun k => (x k : ℂ)) * U) (i,j) (i,j)).re

theorem agrees (U : Basis F R) (w : F → ℝ) (x : F × R → ℝ) (j : R) :
    avg U w x j = MixedPort.take (z U) w x j := by
  unfold avg MixedPort.take
  apply sum_congr rfl
  intro i _
  rw [mul_apply, Complex.re_sum, mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [mul_diagonal, conjTranspose_apply, Complex.star_def, z]
  rw [mul_right_comm, Complex.conj_mul']
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

theorem rows (U : Basis F R) (unit : Uᴴ * U = 1) (i : F) (j : R) :
    ∑ k, z U i j k = 1 := by
  apply Complex.ofReal_injective
  unfold z
  have col : (Uᴴ * U) (i,j) (i,j) = ((∑ k, ‖U k (i,j)‖^2 : ℝ) : ℂ) := by
    simp only [mul_apply, conjTranspose_apply, Complex.star_def, Complex.ofReal_sum,
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  rw [← col, unit, one_apply_eq, Complex.ofReal_one]

theorem cols (U : Basis F R) (unit : Uᴴ * U = 1) (k : F × R) :
    ∑ j, ∑ i, z U i j k = 1 := by
  have other : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    exact (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp unit
  have h := rows Uᴴ other k.1 k.2
  rw [sum_comm]
  simpa only [Fintype.sum_prod_type, z, conjTranspose_apply, norm_star, Prod.mk.eta] using h

theorem live (U : Basis F R) (unit : Uᴴ * U = 1) (w : F → ℝ) (hw : ∀ i, 0 ≤ w i)
    (mass : ∑ i, w i = 1) (x : F × R → ℝ) (hx : ∀ k, 0 < x k) (j : R) :
    0 < MixedPort.take (z U) w x j := by
  have witness {S : Type} [Fintype S] (f : S → ℝ) (norm : ∑ i, f i = 1) :
      ∃ i, 0 < f i := by
    by_contra! h
    have a := sum_nonpos (s := univ) (fun i _ => h i)
    linarith
  obtain ⟨i, hi⟩ := witness w mass
  obtain ⟨k, hk⟩ := witness (z U i j) (rows U unit i j)
  have nn (b : F) (a : F × R) : 0 ≤ z U b j a * (w b * x a) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (hw b) (hx a).le)
  exact sum_pos' (fun b _ => sum_nonneg fun a _ => nn b a)
    ⟨i, mem_univ _, sum_pos' (fun a _ => nn i a)
      ⟨k, mem_univ _, mul_pos hk (mul_pos hi (hx k))⟩⟩

theorem delivery {p : ℝ} (hp : 1 < p) (U : Basis F R) (unit : Uᴴ * U = 1)
    (w : F → ℝ) (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (x : F × R → ℝ) (hx : ∀ k, 0 < x k) :
    (total p w)^(1-1/(1-p)) * (∑ j, (avg U w x j)^(1/(1-p))) ≤
    ∑ k, (x k)^(1/(1-p)) := by
  simp only [agrees]
  exact MixedPort.bound hp (z U) w x (fun _ _ _ => sq_nonneg _) hw hx
    (rows U unit) (cols U unit) (live U unit w hw mass x hx)

theorem cost [Nonempty F] [Nonempty R] {p : ℝ} (hp : 1 < p)
    (U : Basis F R) (unit : Uᴴ * U = 1)
    (w : F → ℝ) (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (x : F × R → ℝ) (hx : ∀ k, 0 < x k) :
    log ((∑ k, (x k)^(1/(1-p))) / ((Fintype.card F : ℝ) * Fintype.card R)) / (1/(1-p))
    - (p-1)*(log (Fintype.card F) - (1-1/(1-p))*log (total p w)) ≤
    log ((∑ j, (avg U w x j)^(1/(1-p))) / (Fintype.card R : ℝ)) / (1/(1-p)) := by
  have pos := probability p w hw mass
  have hy : ∀ j, 0 < avg U w x j := fun j => by
    rw [agrees]; exact live U unit w hw mass x hx j
  exact reading hp pos (by positivity) (by positivity)
    (sum_pos (fun k _ => rpow_pos_of_pos (hx k) _) univ_nonempty)
    (sum_pos (fun j _ => rpow_pos_of_pos (hy j) _) univ_nonempty)
    (delivery hp U unit w hw mass x hx)

#print axioms cost
#print axioms agrees
#print axioms rows
#print axioms cols
#print axioms live
#print axioms delivery
end MixedBasis
