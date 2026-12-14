import ScoreGate

/- A common young-only command removes dependence on the row present
   before the store. The final joint vote is made by the reader. -/
noncomputable section
open Finset AgeCoins ScoreGate ScoreFaces AgeRisk
namespace ScoreRun

def question (c : Cmd) (f : ScoreFaces.Test) (x : Rows) := f x.1 (ScoreGate.choose c x)
def warm : Cmd := (false,true)
def both : Cmd := (false,false)
def suffix (n : ℕ) := send warm :: List.replicate n (send both)
def inputs (b : Bool) (n : ℕ) := send (true,b) :: suffix n

theorem first (x : Row) (b : Bool) (f : ScoreFaces.Test) :
    trial (question warm f) x b = walk b 0 f := by
  have t : ∑ y, chance x y = 1 := AgeChannel.total q (Equiv.refl Row) x
  unfold trial
  simp only [question,warm,ScoreGate.choose,Bool.false_eq_true,if_false,if_true,mul_assoc,
    ← mul_sum,← sum_mul,t,one_mul]
  rfl

theorem next (c : Cmd) (p : State → ℝ) (f : ScoreFaces.Test) :
    avg (advance p (send c)) (question both f) = avg p (question c (again f)) :=
  ScoreGate.step _ _ _

theorem simulate (b : Bool) (n : ℕ) (p : State → ℝ) (h : AgeEcho.Law p) (f : ScoreFaces.Test) :
    avg ((inputs b n).foldl advance p) (question both f) = walk b (n+1) f := by
  induction n generalizing f with
  | zero =>
    simp only [inputs,suffix,List.replicate_zero,List.foldl_cons,List.foldl_nil]
    rw [next,ScoreGate.step]
    have e (x : Rows) : ScoreGate.choose (true,b) x = b := rfl
    simp only [avg,e,first,← sum_mul,h.2,one_mul]
    rfl
  | succ n ih =>
    have e : inputs b (n+1) = inputs b n ++ [send both] := by
      simp [inputs,suffix,List.replicate_add]
    rw [e,List.foldl_append,List.foldl_cons,List.foldl_nil,next]
    exact ih (again f)

#print axioms first
#print axioms next
#print axioms simulate
end ScoreRun
