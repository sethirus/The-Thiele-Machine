import CollectiveWindow

/- Each trace starts with a write, followed by d blanks. Its probability
   weights need not factor over time. A second crossing can undo a first. -/
noncomputable section
open Real Finset CollectiveWash CollectiveTilt CollectiveWindow
namespace CollectiveReadout

abbrev Path (n d : ℕ) := Fin (d+1) → Word n

variable {n d m : ℕ} {q D G : ℝ}

structure Trace (n d m : ℕ) (q D G : ℝ) where
  weight : Path n d → ℝ
  prob : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1
  window : Fin (d+1) → Window n m q D G
  marginal : ∀ i (f : ℝ → ℝ),
    ∑ x, weight x * f (excess (x i)) = expect ((window i).μ 0) f

def wrong (x : Path n d) : Bool :=
  (∑ i, if excess (x i) < 0 then (1 : ℕ) else 0) % 2 == 1

def error (r : Trace n d m q D G) :=
  ∑ x, r.weight x * (if wrong x then (1 : ℝ) else 0)

theorem count (x : Path n d) :
    (if wrong x then (1 : ℝ) else 0) ≤ ∑ i, test q 0 (excess (x i)) := by
  have ge (i : Fin (d+1)) : 0 ≤ test q 0 (excess (x i)) := by
    rw [test]; split <;> norm_num
  split
  next h =>
    have someFlip : ∃ i, excess (x i) < 0 := by
      by_contra! no
      simp [wrong, not_lt.mpr (no _)] at h
    obtain ⟨i,hi⟩ := someFlip
    apply le_trans _ (single_le_sum (f := fun j => test q 0 (excess (x j)))
      (fun j _ => ge j) (mem_univ i))
    simp [test,hi]
  exact sum_nonneg fun i _ => ge i

theorem read (a : 0 < q) (b : q < 1) (hn : 0 < n)
    (hd : 0 ≤ D) (hg : 0 ≤ G) {L : ℝ}
    (low : ∀ i < m, L ≤ CollectiveRate.price (q^2) i) (small : residue q D n ≤ L*G)
    (r : Trace n d m q D G) :
    error r ≤ ((d : ℝ)+1) * bound q D G L n m := by
  calc
    _ ≤ ∑ x, r.weight x * ∑ i, test q 0 (excess (x i)) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (count x) (r.prob x)
    _ = ∑ i, expect ((r.window i).μ 0) (test q 0) := by
      simp_rw [mul_sum, ← r.marginal]
      exact sum_comm
    _ ≤ ∑ _i : Fin (d+1), bound q D G L n m :=
      sum_le_sum fun i _ => crossing a b hn hd hg low small (r.window i)
    _ = _ := by simp

theorem distinguish (a : 0 < q) (b : q < 1) (hn : 0 < n)
    (hd : 0 ≤ D) (hg : 0 ≤ G) {L ε : ℝ}
    (low : ∀ i < m, L ≤ CollectiveRate.price (q^2) i) (small : residue q D n ≤ L*G)
    (zero one : Trace n d m q D G)
    (close : (1-error one) - error zero ≤ ε) :
    1-ε ≤ 2 * ((d:ℝ)+1) * bound q D G L n m := by
  linarith [read a b hn hd hg low small zero, read a b hn hd hg low small one]

end CollectiveReadout
#print axioms CollectiveReadout.count
#print axioms CollectiveReadout.read
#print axioms CollectiveReadout.distinguish
