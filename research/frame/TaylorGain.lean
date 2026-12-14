import HessianGain

/- Scalar integral remainder, valid also for tied eigenvalues. -/
noncomputable section
open intervalIntegral
namespace TaylorGain

def g (x : ℝ) := 2 * x^2 * Real.log x
def slope (x : ℝ) := 2 * x + 4 * x * Real.log x
def line (x y s : ℝ) := (1-s)*x+s*y

lemma pos {x y s : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    0 < line x y s := by
  unfold line
  rcases hs.1.eq_or_lt with e|e
  · subst s; simpa using hx
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) hx.le) (mul_pos e hy)

def remainder (x y s : ℝ) := (1-s) * (6 + 4 * Real.log (line x y s))

lemma cont {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ContinuousOn (remainder x y) (Set.Icc 0 1) := by
  unfold remainder
  exact (by fun_prop : ContinuousOn (fun s : ℝ => 1-s) _).mul
    (continuousOn_const.add (continuousOn_const.mul
      (ContinuousOn.log (by unfold line; fun_prop) fun _ h => (pos hx hy h).ne')))

theorem scalar {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    g y - g x - slope x * (y-x) =
    (y-x)^2 * ∫ s in (0:ℝ)..1, remainder x y s := by
  let f := fun s => g (line x y s) + (1-s) * (y-x) * slope (line x y s)
  have d : ∀ s ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt f ((y-x)^2 * remainder x y s) s := by
    rw [Set.uIcc_of_le zero_le_one]
    intro s hs
    have h := (pos hx hy hs).ne'
    have l : HasDerivAt (line x y) (y-x) s := by
      convert (((hasDerivAt_id' s).const_sub 1).mul_const x).add
        ((hasDerivAt_id' s).mul_const y) using 1
      ring
    have a := l.log h
    have b := (((l.pow 2).const_mul 2).mul a)
    have c := (l.const_mul 2).add ((l.const_mul 4).mul a)
    convert b.add ((((hasDerivAt_id' s).const_sub 1).mul_const (y-x)).mul c) using 1
    unfold remainder
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    field_simp
    ring
  have eq := integral_eq_sub_of_hasDerivAt d
    (((cont hx hy).intervalIntegrable_of_Icc zero_le_one).const_mul ((y-x)^2))
  rw [integral_const_mul] at eq
  rw [eq]
  simp only [f, line, sub_self, zero_mul, one_mul, sub_zero, add_zero, zero_add]
  ring

#print axioms cont
#print axioms scalar
end TaylorGain
