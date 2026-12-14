import WidthClock
import Alarm

/- Give each card n physical positions, without a restriction on
   the shortage. The bell and the pair face the same mask test. -/
noncomputable section
open Real Finset Majority Watch Alarm WidthClock FairWidth
namespace WidthBell
variable {n t : ℕ} {p : Prob} {δ : ℝ}

def respond (q : ProbDistribution (Word n)) (a : Word n → Prob) (m : Word n) :=
  ∑ s, (a s : ℝ) * q (Mask.swap m s)

theorem caps (q : ProbDistribution (Word n)) (a : Word n → Prob) (m : Word n) :
    0 ≤ respond q a m ∧ respond q a m ≤ 2 := by
  have total : (∑ s, (q s : ℝ)) = 1 := q.2
  unfold respond
  refine ⟨sum_nonneg fun s _ => mul_nonneg (a s).2.1 (q _).2.1,?_⟩
  calc
    _ ≤ ∑ s, (q (Mask.swap m s) : ℝ) :=
      sum_le_sum fun s _ => mul_le_of_le_one_left (q _).2.1 (a s).2.2
    _ ≤ 2 := by rw [Mask.shift m (fun s => (q s : ℝ)),total]; norm_num

theorem read (p : Prob) (q : ProbDistribution (Word n)) (a : Word n → Prob) :
    chance a (Mask.noisy p q) =
      ∑ m ∈ (univ : Word n).powerset, weight p m * respond q a m := by
  simp only [chance,Mask.entry,respond,Mask.all,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun m _ => sum_congr rfl fun s _ => by ring

theorem ring (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2) (dp : 0 < δ)
    (target : δ < 1/2) (a : Card) (pos : 0 < a.n) :
    tax p δ a.n ≤ falseAlarm p a := by
  unfold falseAlarm
  rw [read]
  apply middle hp half dp pos (respond a.start a.ask) (caps _ _)
  change δ ≤ ∑ m ∈ (univ : Word a.n).powerset, weight (Mask.fair:ℝ) m * respond a.start a.ask m
  rw [← read]
  simpa only [chance,Mask.blank] using (target.le.trans a.detects)

theorem ceiling (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2) (dp : 0 < δ)
    (target : δ < 1/2) (pos : 0 < n) (a : ℕ → Card) (h : ∀ j < t, (a j).n = n)
    (success : errors p a t ≤ 1/2-δ) :
    (t:ℝ)*tax p δ n ≤ 1/2-δ := by
  have e (j : ℕ) (hj : j ∈ range t) : tax p δ n ≤ falseAlarm p (a j) := by
    rw [← h j (mem_range.mp hj)]
    exact ring hp half dp target _ (by rw [h j (mem_range.mp hj)]; exact pos)
  simpa only [sum_const,card_range,nsmul_eq_mul] using (sum_le_sum e).trans success

#print axioms caps
#print axioms read
#print axioms ring
#print axioms ceiling
end WidthBell
