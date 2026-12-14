import AgeTest

/- Start as far back as desired. The same limiting distribution works
   for every finite continuation, followed by any final measurement. -/
noncomputable section
open Filter Matrix Finset AgeNoise AgeState AgeChannel AgeTest
open scoped Topology
namespace AgeEnd

variable {I F R : Type} [Fintype I] [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
variable {q : ℝ} (bits : F × R ≃ (I → Bool)) (g : Equiv.Perm (F × R))

def tends (M : ℕ → Box F R) (N : Box F R) :=
  ∀ x y, Tendsto (fun n => M n x y) atTop (𝓝 (N x y))

theorem next (q : ℝ) (z : F) {M : ℕ → Box F R} {N : Box F R} (h : tends M N) :
    tends (fun n => tick q bits g z (M n)) (tick q bits g z N) := by
  have a : tends (fun n => install z (M n)) (install z N) := by
    intro x y
    by_cases e : x.1=z ∧ y.1=z
    · simp only [install,of_apply,if_pos e]
      exact tendsto_finset_sum univ fun b _ => h (b,x.2) (b,y.2)
    · simp [install,e]
  intro x y
  simp only [tick,layer,of_apply,permute]
  exact tendsto_finset_sum univ fun i _ =>
    tendsto_finset_sum univ fun j _ => (a (g.symm i) (g.symm j)).mul_const _

theorem after (q : ℝ) (zs : List F) {M : ℕ → Box F R} {N : Box F R} (h : tends M N) :
    tends (fun n => zs.foldl (fun X z => tick q bits g z X) (M n))
      (zs.foldl (fun X z => tick q bits g z X) N) := by
  induction zs generalizing M N with
  | nil => exact h
  | cons z zs ih => exact ih (next bits g q z h)

theorem continuations [DecidableEq I] (lo : 0 < q) (hi : q < 1) (h : ℕ → F) :
    ∃ w, AgeEcho.Law w ∧ ∀ M : ℕ → Box F R, (∀ n, density (M n)) →
      ∀ (zs : List F) (E : Box F R),
      Tendsto (fun n => yes E (zs.foldl (fun X z => tick q bits g z X)
        (AgeStart.history bits g q n h (M n)))) atTop
        (𝓝 (expectation (zs.foldl (fun p z => step q bits g z p) w) (diagLaw E))) := by
  obtain ⟨w,law,t⟩ := AgeStart.reservoir bits g lo hi h
  refine ⟨w,law,fun M ok zs E => ?_⟩
  have k := after bits g q zs (M := fun n => AgeStart.history bits g q n h (M n))
    (N := classical w) (t M ok)
  rw [AgeChannel.run] at k
  exact read_limit k E

#print axioms AgeTest.read_limit
#print axioms next
#print axioms after
#print axioms continuations
end AgeEnd
