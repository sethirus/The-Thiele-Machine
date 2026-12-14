import AgeKernel
import OneRow

/- Give the reader the entire last surviving word before the last
   operation. Any conditional chance of saying yes is allowed. -/
noncomputable section
open AgeCoins AgeKernel AgeTable
namespace OldWires
abbrev Test := List Bool → ℝ

def sample (b : ℕ) (f : Test) := faces (row b) f / 20^15
def mix (a : ℝ) (f : Test) := OneRow.read a (sample 0 f) (sample 1 f)
def vote (c : Option Bool) (x : List Bool) : ℕ :=
  match c with
  | some b => b.toNat
  | none => first (ones x)

def follow (c : ℕ → Option Bool) (a : ℝ) : ℕ → Test → ℝ
  | 0 => mix a
  | n+1 => fun f => follow c a n (fun x => sample (vote (c n) x) f)

theorem scale (x : List Bool) (f : Test) (a d : ℝ) :
    faces x (fun y => a*f y+d) = a*faces x f + 20^x.length*d := by
  induction x generalizing f d with
  | nil => simp [faces]
  | cons b x ih =>
    rw [faces,faces,List.length_cons,pow_succ]
    refine Eq.trans ?_ ((ih (fun y => 19*f (b::y)+f ((!b)::y)) (20*d)).trans ?_)
    · apply on_length
      intros
      ring
    · ring

theorem affine (b : ℕ) (f : Test) (a d : ℝ) :
    sample b (fun y => a*f y+d) = a*sample b f + d := by
  unfold sample
  rw [scale,show (row b).length = 15 by simp [row]]
  ring

theorem mono (x : List Bool) (f g : Test)
    (e : ∀ y, List.length y = x.length → f y ≤ g y) : faces x f ≤ faces x g := by
  induction x generalizing f g with
  | nil => exact e [] rfl
  | cons b x ih =>
    rw [faces,faces]
    apply ih
    intro y hy
    exact add_le_add (mul_le_mul_of_nonneg_left (e (b :: y) (by simp [hy])) (by norm_num))
      (e ((!b) :: y) (by simp [hy]))

theorem bounded (f : Test) (ok : ∀ y, List.length y = 15 → f y ∈ Set.Icc (0:ℝ) 1)
    (b : ℕ) : sample b f ∈ Set.Icc (0:ℝ) 1 := by
  have eq (d : ℝ) : sample b (fun _ => d) = d := by simpa using affine b f 0 d
  constructor
  · calc
      _ = _ := (eq 0).symm
      _ ≤ _ := div_le_div_of_nonneg_right (mono _ _ _ fun y hy =>
        (ok y (by simpa [row] using hy)).1) (by positivity)
  · calc
      _ ≤ sample b (fun _ => 1) := div_le_div_of_nonneg_right (mono _ _ _ fun y hy =>
        (ok y (by simpa [row] using hy)).2) (by positivity)
      _ = _ := eq 1

theorem count_vote (b : ℕ) (hb : b < 2) :
    sample b (fun y => (vote none y : ℝ)) = (init b (fun _ i => i) : ℝ)/20^15 := by
  rw [← start_sum b (fun _ i => i)]
  exact congrArg (fun z : ℝ => z/20^15)
    (young_counts b hb (fun i => (first i : ℝ)))

theorem weight (a : ℝ) (c : Option Bool) :
    mix a (fun x => (vote c x : ℝ)) = OneRow.transition c a := by
  unfold mix OneRow.read
  cases c with
  | some b =>
    have k (n : ℕ) (d : ℝ) : sample n (fun _ => d) = d := by
      simpa using affine n (fun _ => 0) 0 d
    simp only [vote,k,OneRow.transition]
    cases b <;> simp
  | none =>
    have u : (init 1 (fun _ i => i) : ℝ) + Ages.badFirst = 20^15 := by
      exact_mod_cast OneRow.probabilities.2.1
    rw [count_vote 0 (by decide),count_vote 1 (by decide),OneRow.probabilities.1,
      show (init 1 (fun _ i => i) : ℝ) = 20^15 - Ages.badFirst by linarith]
    unfold OneRow.transition OneRow.margin OneRow.tailWeight
    ring

theorem push (a : ℝ) (c : Option Bool) (f : Test) :
    mix a (fun x => sample (vote c x) f) = mix (OneRow.transition c a) f := by
  have e : (fun x => sample (vote c x) f) =
      (fun x => (sample 1 f-sample 0 f)*(vote c x : ℝ)+sample 0 f) := by
    funext x
    have h : vote c x = 0 ∨ vote c x = 1 := by
      cases c with
      | some b => cases b <;> simp [vote]
      | none => simp only [vote,first]; split <;> simp
    rcases h with h|h <;> simp [h]
  rw [e,← weight]
  unfold mix OneRow.read
  rw [affine 0 (fun x => (vote c x : ℝ)),affine 1 (fun x => (vote c x : ℝ))]
  ring

theorem reduce (c : ℕ → Option Bool) (a : ℝ) (n : ℕ) (f : Test) :
    follow c a n f = mix (OneRow.evolve c a n) f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [follow,ih,push,OneRow.evolve]

theorem upper (c : ℕ → Option Bool) {a b : ℝ} (diff : |a-b| ≤ 1)
    (f : Test) (ok : ∀ y, List.length y = 15 → f y ∈ Set.Icc (0:ℝ) 1) :
    |follow c a 12999998 f - follow c b 12999998 f| < 9/1000 := by
  rw [reduce,reduce]
  apply OneRow.upper c diff
  obtain ⟨l,u⟩ := bounded f ok 0
  obtain ⟨l',u'⟩ := bounded f ok 1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

#print axioms bounded
#print axioms weight
#print axioms push
#print axioms reduce
#print axioms upper
end OldWires
