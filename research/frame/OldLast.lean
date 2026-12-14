import OldMix
import AgeEnd
import OldWidth

/- Pull the last test back across the *whole* last noisy output,
   then across each common command on the single surviving row. -/
noncomputable section
open Finset AgeShift AgeLayout OldMix AgeRisk AgeTest AgeNoise
namespace OldLast
variable {r m pad : ℕ} {q : ℝ}

def last (q : ℝ) (z : Port r pad) (f : Whole r 0 pad → ℝ) (x : Board r 0) :=
  ∑ y, kernel q (bits r 0 pad) (circuit q r 0 pad (z,x)) y * f y

theorem reduce (q : ℝ) (z : Port r pad) (f p : Whole r 0 pad → ℝ) :
    expectation (AgeChannel.step q (bits r 0 pad) (circuit q r 0 pad) z p) f =
      ∑ x, p x * last q z f x.2 := by
  simp only [expectation,AgeEcho.expand,sum_mul]
  rw [sum_comm]
  simp only [mul_assoc,← mul_sum,last]

theorem range {S : Type} [Fintype S] {p : S → ℝ} (law : AgeEcho.Law p) {f : S → ℝ}
    (ok : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) : (∑ i, p i*f i) ∈ Set.Icc (0:ℝ) 1 := by
  exact ⟨sum_nonneg fun i _ => mul_nonneg (law.1 i) (ok i).1,
    (sum_le_sum (s := univ) fun i _ => mul_le_of_le_one_right (law.1 i) (ok i).2).trans
      law.2.le⟩

theorem final (lo : 0 < q) (hi : q < 1) (z : Port r pad) {f : Whole r 0 pad → ℝ}
    (ok : coin f) (b : Bool) : mean q (last q z f) b ∈ Set.Icc (0:ℝ) 1 := by
  apply range (p := OldBin.weight q)
  · exact ⟨fun x => prod_nonneg fun i _ => (prob_pos lo hi _).le, OldBin.total q _⟩
  · intro x
    apply range _ ok
    exact ⟨fun y => (pow_nonneg (show 0 ≤ (1-q)/2 by linarith) _).trans
      (AgeChannel.common lo hi _ _ _), AgeChannel.total _ _ _⟩

def back (q : ℝ) (cs : List (Bool × Bool)) (f : Board r 0 → ℝ) :=
  cs.foldr (fun c g => pull q c g) f

theorem shrink (lo : 0 < q) (hi : q < 1) (cs : List (Bool × Bool))
    (z : Port (2*m+1) pad) {f : Whole (2*m+1) 0 pad → ℝ} (ok : coin f) :
    |mean q (back q cs (last q z f)) true - mean q (back q cs (last q z f)) false| ≤
      (1-2*OldRate.tail q m)^cs.length := by
  induction cs with
  | nil =>
    rw [List.length_nil,pow_zero]
    have ⟨a,b⟩ := final lo hi z ok true
    have ⟨c,d⟩ := final lo hi z ok false
    simp only [back,List.foldr_nil]
    exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
  | cons c cs ih =>
    rw [List.length_cons,pow_succ']
    exact (OldMix.next lo hi c _).trans
      (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (OldRate.half lo hi m).le))

#print axioms reduce
#print axioms range
#print axioms final
#print axioms shrink
end OldLast
