import ReaderMemory
import Parity

/- At fixed width, cumulative false alarms stop the reader sooner
   than the voting memory for an interval of even durations. -/
noncomputable section
open Majority DropLast
namespace Longer
variable {A q : ℝ} {D n : ℕ} {p : Prob}

theorem interval (a : 0 < A) (b : A < 1/2) (small : q ≤ A^2/8)
    (lo : A + A^2/4 ≤ ((D*2:ℕ):ℝ)*q) (hi : ((D*2:ℕ):ℝ)*q ≤ A+A^2/2) :
    1-A ≤ (1+(1-2*q)^(D*2))/2 := by
  push_cast at lo hi
  have h := one_add_mul_le_pow (a := -(2*q)) (by nlinarith) D
  rw [← sub_eq_add_neg] at h
  have u := pow_le_pow_left₀ (show 0 ≤ 1-(D:ℝ)*(2*q) by nlinarith)
    (show 1-(D:ℝ)*(2*q) ≤ (1-2*q)^D by linarith) 2
  have w := pow_le_pow_left₀ a.le (show A ≤ (D:ℝ)*2*q by nlinarith) 2
  rw [pow_mul]
  nlinarith only [u,w,hi]

theorem days (a : 0 < A) (pos : 0 < q) (small : q ≤ A^2/8) :
    ∃ D : ℕ, 0 < D*2 ∧ A + A^2/4 ≤ ((D*2:ℕ):ℝ)*q ∧
      ((D*2:ℕ):ℝ)*q ≤ A+A^2/2 := by
  let x := (A+A^2/2)/(2*q)
  have up := (le_div_iff₀ (by positivity : 0 < 2*q)).mp (Nat.floor_le (show 0 ≤ x by unfold x; positivity))
  have down := (div_lt_iff₀ (by positivity : 0 < 2*q)).mp (Nat.lt_floor_add_one x)
  refine ⟨⌊x⌋₊,?_,?_,?_⟩
  · by_contra! bad
    have e : ⌊x⌋₊ = 0 := by omega
    rw [e,Nat.cast_zero] at down
    nlinarith
  · push_cast
    linarith
  · push_cast
    linarith

theorem gap (odd : Odd n) (hp : 0 < (p:ℝ)) (lt : (p:ℝ) < 1/2)
    (a : 0 < A) (b : A < 1/2) (pos : 0 < Majority.failure p n)
    (small : Majority.failure p n ≤ A^2/8) :
    ∃ t : ℕ, 0 < t ∧ RefillRun.can p n ((t-1)*(n-1)) t (1-A) ∧
      ∀ r : ℕ, WidthLaw.bell p (1/2-A) r n → (1+A/4)*(r:ℝ) ≤ t := by
  obtain ⟨D,h,u,v⟩ := days a pos small
  have enough := interval a b small u v
  refine ⟨D*2,h,?_,?_⟩
  · generalize D*2=t at enough h ⊢
    cases t with
    | zero => omega
    | succ k =>
      obtain ⟨enc,C,R,bill,f,c,s⟩ := Parity.protocol odd p k pos.le (by nlinarith)
      exact ⟨enc,C,R,bill,f,c,enough.trans s⟩
  · intro r ok
    have cost := (ReaderMemory.iff_card hp lt (i := (none : Option (Fin n)))
      (l := n) ⟨odd,rfl⟩).mp ok
    apply le_of_mul_le_mul_right _ pos
    rw [mul_assoc]
    nlinarith [mul_le_mul_of_nonneg_left cost (show 0 ≤ 1+A/4 by linarith)]

#print axioms interval
#print axioms days
#print axioms gap
end Longer
