import Leak

/- Two reports on precisely the same run. One can see only the final
   word. The other can read the record of which digits changed. -/
noncomputable section
open Majority Real Finset Watch Rivals
namespace Record
variable {n : ℕ}

def report (p : Prob) (q : ProbDistribution (Word n)) (f : Word n → Word n → Prob) :=
  ∑ s, ∑ m, (f s m : ℝ) * (weight p m * q (Mask.swap m s))

theorem word (p : Prob) (q : ProbDistribution (Word n)) (f : Word n → Prob) :
    report p q (fun s _ => f s) = chance f (Mask.noisy p q) := by
  simp only [report,chance, Mask.entry,mul_sum]

theorem record (p : Prob) (q : ProbDistribution (Word n)) (f : Word n → Prob) :
    report p q (fun _ m => f m) = chance f (Mask.noisy p (zeros n)) := by
  unfold report chance
  rw [sum_comm]
  have h : ∑ s, (q s : ℝ) = 1 := q.2
  simp_rw [← mul_sum, Mask.shift _ (fun s => (q s : ℝ)), h,mul_one,from_zeros]

theorem unchanged (p : Prob) (f : Word n → Prob) :
    report p (common n) (fun s _ => f s) =
      report Mask.fair (common n) (fun s _ => f s) := by
  simp only [word,chance,stationary]

theorem contrast : ∃ (p : Prob) (q : ProbDistribution (Word 3)),
    0 < (p:ℝ) ∧ (p:ℝ) < 1/2 ∧ Shortage.lack q = 0 ∧
    (∀ f : Word 3 → Prob, 1/2 ≤ report Mask.fair q (fun s _ => f s) →
      1/4 ≤ report p q (fun s _ => f s)) ∧
    (∃ f : Word 3 → Prob, report Mask.fair q (fun _ m => f m) = 1/2 ∧
      report p q (fun _ m => f m) < 1/4) := by
  obtain ⟨p,f,hp,half,y,e⟩ := Leak.fails
  refine ⟨p,common 3,hp,half,Leak.zero _,?_,f,?_,?_⟩
  · intro g a
    rw [word] at a ⊢
    have h := Words.event hp half (common 3) g (by simpa only [chance,Mask.blank] using a)
    simpa only [Leak.zero,mul_zero,exp_zero,chance] using h
  · rwa [record]
  · rw [record]
    simpa only [Leak.zero,mul_zero,exp_zero] using e
#print axioms word
#print axioms record
#print axioms unchanged
#print axioms contrast
end Record
