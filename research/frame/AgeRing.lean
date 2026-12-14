import AgeStream
import AgeVotes

/- Change the address of each independent flip from tick and row
   to birth and age. A cyclic shift fills unused addresses before
   the corresponding row first contains any part of the message. -/
noncomputable section
open Finset AgeShift AgeStream AgeLayout AgeRisk
namespace AgeRing
variable {r d L : ℕ}

def shift (L : ℕ) (j : Fin (d+1)) : Equiv.Perm (Fin (d+1+L)) :=
  Equiv.subRight (j.castAdd L)

def sheet (r d L : ℕ) : Tape r d L ≃ Sheet r d (d+1+L) where
  toFun w t j i := w (shift L j t) i j
  invFun w t i j := w ((shift L j).symm t) j i
  left_inv w := by funext t i j; simp
  right_inv w := by funext t j i; simp

theorem weights (q : ℝ) (w : Tape r d L) :
    chance q (sheet r d L w) = AgeVotes.law q w := by
  unfold chance
  rw [prod_comm]
  have s (j : Fin (d+1)) :
      ∏ t, ∏ i, prob q (sheet r d L w t j i) = ∏ t, ∏ i, prob q (w t i j) :=
    Equiv.prod_comp (shift L j) (fun t => ∏ i, prob q (w t i j))
  simp_rw [s]
  rw [prod_comm]
  exact prod_congr rfl fun _ _ => prod_comm

theorem live (u : ℕ → Board r d) (w : Tape r d L)
    (t : Fin (d+1+L)) (j : Fin (d+1)) (ok : j.val ≤ t.val) :
    sheet r d L w t j = hits u w (t.val+1) j := by
  have a : shift L j t = born d L (t.val+1) j := by
    apply Fin.ext
    have l : j.castAdd L ≤ t := ok
    simp [shift,Fin.sub_val_of_le l,born,Nat.mod_eq_of_lt
      (show t.val-j.val < d+1+L by omega)]
  funext i
  simp [sheet,hits,show j.val < t.val+1 by omega,batch,AgeFlips.atBit,a,show j.val ≤ d by omega]

def code (d : ℕ) (b : Bool) : Code :=
  fun t => if t < d+1 then (true,b) else (false,false)

def part (w : Tape r d L) (n : ℕ) (h : n ≤ d+1+L) : Sheet r d n :=
  fun t => sheet r d L w (t.castLE h)

theorem same (q : ℝ) (w : Tape r d L) (b : Bool) (x : Board r d)
    (u : ℕ → Board r d) (n : ℕ) (h : n ≤ d+1+L) :
    ∀ j : Fin (d+1), j.val < n →
      play q (code d b) x n (part w n h) j = run u q w b x n j := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    have l : n ≤ d+1+L := by omega
    have prev := ih l
    have e : Fin.init (part w (n+1) h) = part w n l := rfl
    have c : command q (code d b n) (play q (code d b) x n (part w n l)) =
        command q (code d b n) (run u q w b x n) := by
      by_cases t : n < d+1
      · simp [code,command,t]
      · exact congrArg (command q (code d b n)) (funext fun j => prev j (by omega))
    intro j hj
    have p : part w (n+1) h (Fin.last n) j = hits u w (n+1) j :=
      live u w ⟨n,h⟩ j (by change j.val ≤ n; omega)
    have z : write q (code d b n) (play q (code d b) x n (part w n l)) j =
        write q (code d b n) (run u q w b x n) j := by
      revert hj p
      refine Fin.cases ?_ (fun i => ?_) j
      · intros; simp only [write,gate,push,Fin.cons_zero,c]
      · intro hh _
        have a : i.castSucc.val < n := by simp at hh ⊢; omega
        simp only [write,gate,push,Fin.cons_succ,Fin.init,prev i.castSucc a]
    funext i
    rw [play,e]
    change xor (write q (code d b n) (play q (code d b) x n (part w n l)) j i) (part w (n+1) h (Fin.last n) j i) =
      xor (write q (code d b n) (run u q w b x n) j i) (hits u w (n+1) j i)
    rw [p,z]

theorem whole (q : ℝ) (w : Tape r d L) (b : Bool) (x : Board r d)
    (u : ℕ → Board r d) :
    play q (code d b) x (d+1+L) (sheet r d L w) = run u q w b x (d+1+L) :=
  funext fun j => same q w b x u (d+1+L) le_rfl j (by omega)

#print axioms weights
#print axioms live
#print axioms same
#print axioms whole
end AgeRing
