import AgeRing
import AgeEnd
import AgeRule

/- With the wire layout fixed, one reader looks at the surviving
   board after the last noise layer. It needs no control wire. -/
noncomputable section
open Finset AgeRisk AgeShift AgeLayout AgeRing AgeStream AgeNoise AgeChannel AgeTest
namespace AgeBallot
variable {r d pad : ℕ}
def tally (q : ℝ) (x : Board r d) : ℝ := if vote q x = true then 1 else 0

def reader (q : ℝ) (r d pad : ℕ) : Box (Port r pad) (Board r d) :=
  classical (fun s => tally q s.2)

theorem legal (q : ℝ) (r d pad : ℕ) : effect (reader q r d pad) := by
  apply realize
  intro x
  simp only [tally,Set.mem_Icc]
  split <;> norm_num

def inputs (r d pad : ℕ) (b : Bool) (L : ℕ) :=
  (schedule (code d b) (d+1+L)).map (letter r pad)

theorem suffix (r d pad : ℕ) (b : Bool) (L : ℕ) : inputs r d pad b L =
    List.replicate (d+1) (letter r pad (true,b)) ++
    List.replicate L (letter r pad (false,false)) := by
  have a (n : ℕ) (le : n ≤ d+1) :
      schedule (code d b) n = List.replicate n (true,b) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [schedule,ih (by omega),List.replicate_succ',code,if_pos (by omega)]
  induction L with
  | zero => simp [inputs,a _ le_rfl]
  | succ L ih =>
    unfold inputs at *
    rw [← Nat.add_assoc,schedule,List.map_append,ih,List.map_singleton,List.append_assoc,
      List.replicate_succ' (n := L)]
    simp [code,show ¬d+1+L ≤ d by omega]

theorem average (q : ℝ) (b : Bool) (L : ℕ) (x : Board r d) (u : ℕ → Board r d) :
    mean q (code d b) x (d+1+L) (tally q) = AgeVotes.yes q u x b L := by
  unfold AgeStream.mean
  rw [← Equiv.sum_comp (sheet r d L)
    (fun w => chance q w * tally q (play q (code d b) x (d+1+L) w))]
  apply sum_congr rfl
  intro w _
  rw [weights,whole q w b x u]
  rfl

def signal (q : ℝ) (p : Whole r d pad → ℝ) (L : ℕ) (b : Bool) :=
  expectation ((inputs r d pad b L).foldl
    (fun a z => step q (bits r d pad) (circuit q r d pad) z a) p)
    (AgeState.diagLaw (reader q r d pad))

theorem exact_mean (q : ℝ) (b : Bool) (L : ℕ) (p : Whole r d pad → ℝ)
    (u : ℕ → Board r d) :
    signal q p L b = ∑ x, p x * AgeVotes.yes q u x.2 b L := by
  have e : AgeState.diagLaw (reader q r d pad) = fun s => tally q s.2 := by
    funext i; simp [reader,AgeState.diagLaw,classical]
  unfold signal
  rw [e,inputs,List.foldl_map]
  refine (distribution q (code d b) p (d+1+L) (tally q)).trans ?_
  exact sum_congr rfl fun x _ => congrArg (fun a => p x*a) (average q b L x.2 u)

theorem separate {q ε : ℝ} {k L : ℕ} (sep : AgeDepth.separates q ε d k L)
    {p v : Whole (AgeDepth.length k) d pad → ℝ} (a : AgeEcho.Law p) (z : AgeEcho.Law v) :
    ε < signal q p L true - signal q v L false := by
  let u : ℕ → Board (AgeDepth.length k) d := fun _ _ _ => false
  rw [exact_mean q true L p u,exact_mean q false L v u]
  exact AgeRule.mixtures sep p a.1 a.2 v z.1 z.2 Prod.snd Prod.snd (fun _ => u) (fun _ => u)

#print axioms legal
#print axioms suffix
#print axioms average
#print axioms exact_mean
#print axioms separate
end AgeBallot
