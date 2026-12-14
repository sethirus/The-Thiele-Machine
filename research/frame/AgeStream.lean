import AgeLayout

/- Reveal the masks in chronological order. The functional on the
   last board is arbitrary, so the induction covers every later vote. -/
noncomputable section
open Finset AgeShift AgeRisk AgeLayout
namespace AgeStream
variable {r d pad n : ℕ}

abbrev Sheet (r d n : ℕ) := Fin n → Board r d
abbrev Code := ℕ → Bool × Bool
def schedule (c : Code) : ℕ → List (Bool × Bool)
  | 0 => []
  | n+1 => schedule c n ++ [c n]

def chance (q : ℝ) (w : Sheet r d n) :=
  ∏ t, ∏ j, ∏ i, prob q (w t j i)

def play (q : ℝ) (c : Code) (x : Board r d) : (n : ℕ) → Sheet r d n → Board r d
  | 0, _ => x
  | n+1, w => alter (write q (c n) (play q c x n (Fin.init w))) (w (Fin.last n))

def mean (q : ℝ) (c : Code) (x : Board r d) (n : ℕ) (f : Board r d → ℝ) :=
  ∑ w : Sheet r d n, chance q w * f (play q c x n w)

def extend (r d n : ℕ) : Sheet r d n × Board r d ≃ Sheet r d (n+1) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => Board r d))

theorem last (q : ℝ) (c : Code) (x : Board r d) (n : ℕ) (f : Board r d → ℝ) :
    mean q c x (n+1) f = mean q c x n (pull q (c n) f) := by
  unfold mean
  rw [← Equiv.sum_comp (extend r d n)
    (fun w => chance q w * f (play q c x (n+1) w)),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro w _
  rw [pull,mul_sum]
  apply sum_congr rfl
  intro a _
  change chance q (Fin.snoc w a) * f (play q c x (n+1) (Fin.snoc w a)) = _
  simp [chance,Fin.prod_univ_castSucc,play,mul_assoc]

theorem distribution (q : ℝ) (c : Code) (p : Whole r d pad → ℝ) (n : ℕ)
    (f : Board r d → ℝ) :
    ∑ y, ((schedule c n).foldl (fun v a => send q a v) p) y * f y.2 =
      ∑ x, p x * mean q c x.2 n f := by
  induction n generalizing f with
  | zero => simp [schedule,mean,chance,play]
  | succ n ih =>
    rw [schedule,List.foldl_append,List.foldl_cons,List.foldl_nil,AgeLayout.step,ih]
    simp_rw [last]

#print axioms last
#print axioms distribution
end AgeStream
