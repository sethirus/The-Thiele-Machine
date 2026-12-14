import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Compression after the trace Hessian has supplied a concave increasing
   gain on the diagonal blocks. The zero singular values have weight zero
   and may be assigned any point in the domain. -/
noncomputable section
open Finset Real
namespace BlockGain
variable {ι : Type} [Fintype ι]

theorem diagonal {a c d : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hd : 0 < d)
    (u z : ι → ℝ) (mass : ∑ i, u i ^ 2 = d*c^2)
    (size : ∑ i, (u i * z i)^2 ≤ d*a^2) :
    ∑ i, u i^2/(d*c^2)*z i ≤ a/c := by
  have b := Finset.sum_mul_sq_le_sq_mul_sq univ u (fun i => u i * z i)
  rw [mass] at b
  have k := b.trans (mul_le_mul_of_nonneg_left size (by positivity))
  have r : ∑ i, u i * (u i * z i) ≤ d*c*a := by
    apply le_of_sq_le_sq _ (by positivity)
    convert k using 1
    ring
  calc
    _ = (∑ i, u i * (u i * z i))/(d*c^2) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    _ ≤ (d*c*a)/(d*c^2) := div_le_div_of_nonneg_right r (by positivity)
    _ = _ := by field_simp

theorem compress {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < d)
    (u : ι → ℝ) (z : ι → ℝ × ℝ) (mass : ∑ i, u i ^ 2 = d*c^2)
    (left : ∑ i, (u i * (z i).1)^2 ≤ d*a^2)
    (right : ∑ i, (u i * (z i).2)^2 ≤ d*b^2)
    {D : Set (ℝ × ℝ)} {gain : ℝ × ℝ → ℝ}
    (hg : ConcaveOn ℝ D gain) (hm : MonotoneOn gain D)
    (hz : ∀ i, z i ∈ D) (ht : (a/c,b/c) ∈ D) :
    ∑ i, u i^2 * gain (z i) ≤ d*c^2 * gain (a/c,b/c) := by
  let p (i) := u i^2 / (d*c^2)
  have hp : ∀ i ∈ (univ : Finset ι), 0 ≤ p i := fun i _ => by unfold p; positivity
  have he : ∑ i, p i = 1 := by
    unfold p
    rw [← Finset.sum_div, mass, div_self (by positivity)]
  have inside := hg.1.sum_mem hp he (fun i _ => hz i)
  have le : (∑ i, p i • z i) ≤ (a/c,b/c) := by
    constructor
    · rw [Prod.fst_sum]
      exact diagonal ha hc hd u (fun i => (z i).1) mass left
    · rw [Prod.snd_sum]
      exact diagonal hb hc hd u (fun i => (z i).2) mass right
  have r := (hg.le_map_sum hp he (fun i _ => hz i)).trans (hm inside ht le)
  apply (div_le_iff₀' (show 0 < d*c^2 by positivity)).mp
  rw [Finset.sum_div]
  convert r using 1
  exact Finset.sum_congr rfl (fun i _ => by simp only [smul_eq_mul, p];ring)

theorem average_signs {V : Type} [AddCommGroup V] [Module ℝ V]
    {D : Set V} {J : V → ℝ} (hj : ConcaveOn ℝ D J)
    {x : ι → V} {p : ι → ℝ} (hx : ∀ i, x i ∈ D)
    (hp : ∀ i, 0 ≤ p i) (he : ∑ i, p i = 1)
    {value : ℝ} (same : ∀ i, J (x i) = value) :
    value ≤ J (∑ i, p i • x i) := by
  have h := hj.le_map_sum (t := univ) (fun i _ => hp i) he (fun i _ => hx i)
  simpa only [same, smul_eq_mul, ← Finset.sum_mul, he, one_mul] using h

def g (x : ℝ) := x^2 * log (x^2)

theorem normalize {a b c d U V W gain small : ℝ} (hd : 0 < d)
    (compressed : gain ≤ d*small + 2*W-2*d*g c) :
    (U+V+gain)/(2*d) - ((a^2+b^2+2*c^2)/2)*log ((a^2+b^2+2*c^2)/2) ≤
    ((U/d-g a)+(V/d-g b)+2*(W/d-g c))/2 +
      ((g a+g b+small)/2 - ((a^2+b^2+2*c^2)/2)*log ((a^2+b^2+2*c^2)/2)) := by
  field_simp
  linarith

theorem arbitrary {h e l r : ℝ} (hl : h ≤ 2*l) (hr : h ≤ 2*r)
    (pair : l+r ≤ 2*e) : h ≤ 2*e := by linarith

theorem induction_step {h e ha ea hb eb hc ec hm em : ℝ}
    (a : ha ≤ 2*ea) (b : hb ≤ 2*eb) (c : hc ≤ 2*ec) (wire : hm ≤ 2*em)
    (gain : h ≤ (ha+hb+2*hc)/2 + hm) (cost : (ea+eb+2*ec)/2 + em ≤ e) :
    h ≤ 2*e := by linarith

#print axioms diagonal
#print axioms compress
#print axioms average_signs
#print axioms normalize
#print axioms arbitrary
#print axioms induction_step
end BlockGain
