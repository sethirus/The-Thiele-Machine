import WireBend

/- The logarithmic moment of a vote tilted towards a reversal. The
   coefficient of the quadratic term has to retain the variance. -/
noncomputable section
open Real
namespace CollectiveSign

def up (r x : ℝ) := (1+r)/2 * exp x
def down (r x : ℝ) := (1-r)/2 * exp (-x)
def mass (r x : ℝ) := up r x + down r x
def diff (r x : ℝ) := up r x - down r x
def drift (r x : ℝ) := diff r x / mass r x

variable {r : ℝ}

lemma positive (a : -1 < r) (b : r < 1) (x : ℝ) : 0 < up r x ∧ 0 < down r x := by
  unfold up down
  constructor <;> exact mul_pos (by linarith) (exp_pos _)

lemma derivatives (a : -1 < r) (b : r < 1) (x : ℝ) :
    HasDerivAt (fun t => log (mass r t)) (drift r x) x ∧
    HasDerivAt (drift r) (1 - drift r x ^ 2) x := by
  have p : 0 < mass r x := add_pos (positive a b x).1 (positive a b x).2
  have u : HasDerivAt (up r) (up r x) x := (Real.hasDerivAt_exp x).const_mul _
  have d : HasDerivAt (down r) (-down r x) x := by
    simpa [down] using ((hasDerivAt_id' x).neg.exp.const_mul ((1-r)/2))
  have s : HasDerivAt (mass r) (diff r x) x := by
    simpa only [mass, diff, sub_eq_add_neg] using u.add d
  have e : HasDerivAt (diff r) (mass r x) x := by
    simpa only [diff, mass, sub_neg_eq_add] using u.sub d
  refine ⟨s.log p.ne', ?_⟩
  convert e.div s p.ne' using 1
  unfold drift
  field_simp

theorem sign (a : -1 < r) (b : r < 1) {u : ℝ} (hu : 0 ≤ u) :
    mass r u ≤ exp (r*u + (1-r^2)*u^2/2 + 4*u^3/3) := by
  have p : 0 < mass r u := add_pos (positive a b u).1 (positive a b u).2
  have m0 : mass r 0 = 1 := by simp [mass,up,down]; ring
  have d0 : drift r 0 = r := by simp [drift,m0,diff,up,down]; ring
  rw [← log_le_iff_le_exp p]
  apply sub_nonneg.mp
  apply WireBend.grows (f := fun x => r*x + (1-r^2)*x^2/2 + 4*x^3/3 - log (mass r x))
    (g := fun x => r + (1-r^2)*x + 4*x^2 - drift r x) hu (by simp [m0])
  · intro x _
    convert ((((hasDerivAt_id' x).const_mul r).add
      ((((hasDerivAt_id' x).pow 2).const_mul (1-r^2)).div_const 2)).add
      ((((hasDerivAt_id' x).pow 3).const_mul 4).div_const 3)).sub (derivatives a b x).1 using 1
    ring
  intro x hx
  apply WireBend.grows (f := fun t => r + (1-r^2)*t + 4*t^2 - drift r t)
    (g := fun t => 1-r^2 + 8*t - (1 - drift r t ^ 2)) hx.1 (by simp [d0])
  · intro t _
    convert ((((hasDerivAt_id' t).const_mul (1-r^2)).const_add r).add
      (((hasDerivAt_id' t).pow 2).const_mul 4)).sub (derivatives a b t).2 using 1
    ring
  intro t ht
  apply WireBend.grows (f := fun y => 1-r^2 + 8*y - (1 - drift r y ^ 2))
    (g := fun y => 8 + 2*drift r y*(1-drift r y^2)) ht.1 (by simp [d0])
  · intro y _
    convert (((hasDerivAt_id' y).const_mul 8).const_add (1-r^2)).sub
      (((derivatives a b y).2.pow 2).const_sub 1) using 1
    ring
  intro y _
  obtain ⟨l,h⟩ := positive a b y
  have py : 0 < mass r y := add_pos l h
  have lo : -1 ≤ drift r y := by rw [drift,le_div_iff₀ py]; unfold diff mass; linarith
  have hi : drift r y ≤ 1 := by rw [drift,div_le_iff₀ py]; unfold diff mass; linarith
  have v : 0 ≤ 1 - drift r y ^ 2 := by nlinarith
  nlinarith [mul_nonneg (show 0 ≤ drift r y + 1 by linarith) v]

end CollectiveSign
#print axioms CollectiveSign.sign
